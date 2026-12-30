import Damage
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

/-- The order and additive hypotheses used for an arbitrary positive unit
of length. In particular no rounding of real-valued shortcuts is needed. -/
structure Units (R : Type) extends Trade.Scalar R where
  unit : R
  positive : lt zero unit
  trans : ∀ a b c, lt a b → lt b c → lt a c
  translate : ∀ a b c, lt a b → lt (add a c) (add b c)

variable {R : Type}
def amount (u : Units R) : Nat → R
  | 0 => u.zero
  | n+1 => u.add (amount u n) u.unit

theorem addAmount (u : Units R) (i j : Nat) :
    u.add (amount u i) (amount u j) = amount u (i+j) := by
  induction j with
  | zero =>
    change u.add (amount u i) u.zero = amount u i
    rw [u.commute,u.left]
  | succ j ih =>
    simp only [amount,← u.assoc,ih]; rfl

theorem lessAmount (u : Units R) (h : i<j) : u.lt (amount u i) (amount u j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := u.translate _ _ (amount u j) u.positive
    rw [u.left,u.commute u.unit] at a
    by_cases e : i=j
    · subst i; exact a
    exact u.trans _ _ _ (ih (by omega)) a

def domain (u : Units R) : Prices R where
  ofNat := amount u
  add := u.add
  le := fun x y => ¬ u.lt y x
  plus := addAmount u
  reflect := fun _ _ a => Nat.le_of_not_gt (fun h => a (lessAmount u h))

def Universal (u : Units R) (n p H : Nat) :=
  ∀ (V : Type) (vs : List V) (G : Graph V), vs.Nodup → vs.length=n →
    Valid G vs → ExactOn (domain u) G p H

theorem transfer {u : Units R} (g : Universal u n p H) : EH n p H :=
  exactReduction (domain u) g

theorem extremes {u : Units R} (g : Universal u n p H)
    (sys : Feasible true n p p T) (hn : 2 ≤ n) :
    0 < H ∧ 2*n ≤ (H+1)*(p+2) ∧
    (∀ j, min n p ≤ 2^j → T ≤ 264*(j+1)*((H+1)*(H+1))*p) ∧
    (∀ C, n*n ≤ C*C*p → T ≤ (1+2*C)*H*p) ∧
    (∀ m h b, 0<m → h<(m*m*b)^m → 0<h → 0<m*b →
      n ≤ (m*b)^h → b*(p*p) ≤ n → T ≤ 16*m*H*p) := by
  have eh := transfer g
  exact ⟨nonzero eh hn,base eh,fun _ => general sys eh,fun _ => dense sys eh hn,
    fun _ _ _ => sparse sys eh hn⟩

theorem unavoidable {u : Units R} (g : Universal u vs.length p H)
    (D : Data E s ps vs) (ord : Strict A) (free : Free E A ps.length)
    (drop : List (V × V)) (large : (H+1)*(drop.length+p+ps.length) < s.length) :
    Balance form (remaining E ps vs drop) := by
  apply Classical.byContradiction
  intro no
  have h := Time.law D ord (uncap D free 2) (Nat.le_refl _)
  exact Nat.not_lt.mpr (damaged D (fun _ _ _ _ => h.own) no (transfer g)) large

end Bridge.Clean.Hop.Cone
