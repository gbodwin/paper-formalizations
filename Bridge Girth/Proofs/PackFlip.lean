import PackRounds
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

def put (a : Palette P) (r : P) : Palette P := fun x => a x ∨ x=r

variable {r : P}

theorem choices (d : Nat) (g : Nat → Nat) (u : Nat) (same' : ∀ i, i≠0 → g i=u) :
    total (List.range (d+1)) g = g 0 + d*u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ,total,List.map_append,List.sum_append,← total,ih]
    simp [same',Nat.succ_mul,Nat.add_assoc]

theorem flip (nr : r ∉ ps) (d : Nat) (F : Palette P → Nat) (a : Palette P) :
    sumD (d+1) (r::ps) (fun f => F (enlarge (r::ps) a f)) =
      sumD (d+1) ps (fun f => F (enlarge ps (put a r) f)) +
        d*sumD (d+1) ps (fun f => F (enlarge ps a f)) := by
  rw [sumD,← sScale,← sumAdd]
  apply congrArg
  funext f
  have one : enlarge (r::ps) a (paint f r 0) = enlarge ps (put a r) f := by
    funext x
    by_cases e : x=r
    · subst x; simp [enlarge,put]
    simp [enlarge,put,e,away _ _ e]
  rw [← one]
  apply choices
  intro i ne
  apply congrArg F
  funext x
  by_cases e : x=r
  · subst x; simp [enlarge,ne,nr]
  simp [enlarge,e,away _ _ e]

def hits (d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (d+1)^i + d * hits d i

theorem tally (d i : Nat) : d^i + hits d i = (d+1)^i := by
  induction i with
  | zero => simp [hits]
  | succ i ih =>
    rw [hits,Nat.pow_succ',Nat.pow_succ',Nat.succ_mul d,← ih]
    rw [Nat.mul_add]; omega

end Bridge.Clean.Hop.Packing
