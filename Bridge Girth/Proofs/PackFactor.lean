import PackFlip
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

variable {r : P}

theorem factor (nr : r ∉ ps) (d : Nat) (F : Palette P → Nat) (i : Nat) (a : Palette P) :
    trial (r::ps) (d+1) F i a = hits d i*trial ps (d+1) F i (put a r) +
      d^i*trial ps (d+1) F i a := by
  induction i generalizing a with
  | zero => simp [hits,trial]
  | succ i ih =>
    rw [trial,flip nr d (trial (r::ps) (d+1) F i)]
    have force : ∀ f, trial (r::ps) (d+1) F i (enlarge ps (put a r) f) =
        (d+1)^i*trial ps (d+1) F i (enlarge ps (put a r) f) := by
      intro f
      have a' : put (enlarge ps (put a r) f) r = enlarge ps (put a r) f := by
        funext x; simp only [put,enlarge]; apply propext; grind
      rw [ih,a',← Nat.add_mul,Nat.add_comm (hits d i),tally]
    have plain : ∀ f, trial (r::ps) (d+1) F i (enlarge ps a f) =
        hits d i*trial ps (d+1) F i (enlarge ps (put a r) f) +
          d^i*trial ps (d+1) F i (enlarge ps a f) := by
      intro f
      have a' : put (enlarge ps a f) r = enlarge ps (put a r) f := by
        funext x; simp only [put,enlarge]; apply propext; grind
      rw [ih,a']
    rw [funext force,funext plain,sScale,sumAdd,sScale,sScale,hits,Nat.pow_succ',
      trial,trial,Nat.add_mul,Nat.mul_add d]
    simp only [Nat.mul_assoc,Nat.add_assoc]

theorem few {i : Nat} (h : 2*i ≤ d+1) : hits d i ≤ d^i := by
  have le : (d+1)*hits d i ≤ i*(d+1)^i := by
    clear h
    induction i with
    | zero => simp [hits]
    | succ i ih =>
      rw [hits,Nat.mul_add,Nat.mul_left_comm (d+1) d,Nat.succ_mul i,Nat.pow_succ']
      have t := Nat.mul_le_mul_left d ih
      rw [Nat.mul_left_comm i,Nat.succ_mul d (i*_)]
      omega
  have l := Nat.le_trans (Nat.mul_le_mul_left 2 le)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h)
  rw [Nat.mul_left_comm] at l
  have v := Nat.le_of_mul_le_mul_left l (by omega : 0<d+1)
  have := tally d i
  omega

end Bridge.Clean.Hop.Packing
