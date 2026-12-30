import EndFan
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

noncomputable def live (s : Rows P V) (f : P → Nat) := select s (fun z => f z.1=0)

theorem load (row : ∀ z ∈ s, z.1 ∈ ps) (pd : 0<d) (r : P) :
    d * sumD d ps (fun f => (live s (paint f r 0)).length) ≤
    d^ps.length * (s.length + d * mass s Prod.fst r) := by
  have a : (fun f => (live s (paint f r 0)).length) =
      fun f => total s (fun z => flag (paint f r 0 z.1=0)) :=
    funext (fun _ => (flags _ _).symm)
  rw [a,sSwap,← scale]
  apply Nat.le_trans (m := total s (fun z => d^ps.length*(1+d*flag (z.1=r))))
  · apply mon
    intro z m
    by_cases e : z.1=r
    · simp [e,sConst,flag]
      rw [Nat.mul_comm d]; exact Nat.mul_le_mul_left _ (by omega)
    have b := condition (row z m) (List.mem_range.mpr pd) (fun _ => 1)
    simp only [sConst,Nat.mul_one] at b
    simp only [away _ _ e,show flag (z.1=r)=0 by simp [flag,e],Nat.mul_zero,
      Nat.add_zero,Nat.mul_one]
    exact Nat.le_of_eq b.symm
  rw [scale,add,Dye.const,scale,flags,Nat.mul_one]
  exact Nat.le_refl _

theorem loadBound (row : ∀ z ∈ s, z.1 ∈ ps) (pd : 0<d) (r : P)
    (len : s.length ≤ M) (cap : d * mass s Prod.fst r ≤ M) :
    4 * sumD d ps (fun f => flag (8*M < d*(live s (paint f r 0)).length)) ≤ d^ps.length := by
  by_cases a : M=0
  · have e : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e,live,select,flag,sConst]
  have b := load row pd r
  have u := sMon d ps (F:=fun f => 8*M*flag (8*M < d*(live s (paint f r 0)).length))
    (G:=fun f => d*(live s (paint f r 0)).length) (by intro f; unfold flag; split <;> simp <;> omega)
  rw [sScale,sScale] at u
  have v := Nat.le_trans (Nat.le_trans u b) (Nat.mul_le_mul_left (d^ps.length)
    (show s.length + d*mass s Prod.fst r ≤ 2*M by omega))
  rw [Nat.mul_comm _ (2*M),show 8*M=2*M*4 by omega,Nat.mul_assoc (2*M) 4] at v
  rw [show 8*M=2*M*4 by omega]
  exact Nat.le_of_mul_le_mul_left v (by omega)

end Bridge.Clean.Hop.Packing
