import Wires
set_option autoImplicit false
namespace Bridge.Clean.Hop.Trade
variable {k m n r i j x y : Nat}

abbrev Arc := Nat × Nat
def edges (l : List Nat) := l.zip l.tail
abbrev Family := Nat → List Nat
def unionE (w : Family) (ps : List Nat) := ps.flatMap (fun r => edges (w r))

structure Scalar (R : Type) where
  zero : R
  add : R → R → R
  lt : R → R → Prop
  irrefl : ∀ x, ¬ lt x x
  both : ∀ a b c d, lt a b → lt c d → lt (add a c) (add b d)
  left : ∀ a, add zero a = a
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  commute : ∀ a b, add a b = add b a

variable {R : Type}
def cost (u : Scalar R) (w : Arc → R) (l : List Arc) :=
  l.foldr (fun e s => u.add (w e) s) u.zero

theorem emptyCost (u : Scalar R) (w : Arc → R) : cost u w [] = u.zero := rfl

theorem split (u : Scalar R) (w : Arc → R) (l t : List Arc) :
    cost u w (l++t) = u.add (cost u w l) (cost u w t) := by
  induction l with
  | nil => rw [List.nil_append,emptyCost,u.left]
  | cons a l ih =>
    change u.add (w a) (cost u w (l++t)) = u.add (u.add (w a) (cost u w l)) _
    rw [ih,u.assoc]

theorem perm (u : Scalar R) (w : Arc → R) {l t : List Arc} (h : l.Perm t) :
    cost u w l = cost u w t := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (u.add (w a)) ih
  | swap a b l =>
    change u.add (w b) (u.add (w a) (cost u w l)) =
      u.add (w a) (u.add (w b) (cost u w l))
    rw [← u.assoc,← u.assoc,u.commute (w a) (w b)]
  | trans _ _ ih jh => exact ih.trans jh

def Rival (s : List Arc) (a b : List Nat) : Prop :=
  b.Nodup ∧ b.head? = a.head? ∧ b.getLast? = a.getLast? ∧ b ≠ a ∧ edges b ⊆ s

def Unique (u : Scalar R) (w : Arc → R) (a : Family) (ps : List Nat) :=
  ∀ r ∈ ps, ∀ b, Rival (unionE a ps) (a r) b →
    u.lt (cost u w (edges (a r))) (cost u w (edges b))

theorem sumStrict (u : Scalar R) (w : Arc → R) {a b : Family} {ps : List Nat}
    (ne : ps ≠ []) (h : ∀ r ∈ ps,
      u.lt (cost u w (edges (a r))) (cost u w (edges (b r)))) :
    u.lt (cost u w (unionE a ps)) (cost u w (unionE b ps)) := by
  induction ps with
  | nil => contradiction
  | cons r l ih =>
    have low := h r (by simp)
    by_cases z : l=[]
    · subst l; simpa [unionE] using low
    have high := ih z (fun i m => h i (List.mem_cons_of_mem _ m))
    unfold unionE
    rw [List.flatMap_cons,List.flatMap_cons,split,split]
    exact u.both _ _ _ _ low high

theorem obstruction (u : Scalar R) (w : Arc → R) {a b : Family} {ps : List Nat}
    (ne : ps ≠ []) (valid : ∀ r ∈ ps, Rival (unionE a ps) (a r) (b r))
    (balance : (unionE a ps).Perm (unionE b ps)) : ¬ Unique u w a ps := by
  intro good
  have bad := sumStrict u w (a := a) (b := b) ne (fun r m => good r m _ (valid r m))
  rw [perm u w balance] at bad
  exact u.irrefl _ bad

end Bridge.Clean.Hop.Trade
