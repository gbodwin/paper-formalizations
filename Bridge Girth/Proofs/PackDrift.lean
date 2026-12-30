import PackPotential
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

def Capital (h M : Nat) := (512*h)*wealth h M

structure Frontier (ps : List P) (d h M : Nat) (next : (P → Nat) → Nat) : Prop where
  ready : ∃ (V : Type) (vs : List V) (s : Rows P V) (w : V → Nat)
      (g : (P → Nat) → V → Nat), s.Nodup ∧ vs.Nodup ∧ (∀ z ∈ s, z.2 ∈ vs) ∧
      Ticket s ps d M w ∧ (∀ f z, z ∈ s → f z.1=0 → w z.2 ≤ g f z.2) ∧
      M ≤ 8*h*s.length ∧ ∀ f, total vs (g f) ≤ next f - M

theorem drift {next : (P → Nat) → Nat} (a : Frontier ps d h M next)
    (pos : 0<M) (small : 2*M ≤ 2^h) (step : ∀ f, M≤next f) :
    d^ps.length * (Capital h M + 2^h) ≤ sumD d ps (fun f => Capital h (next f)) := by
  obtain ⟨_,vs,s,w,g,nd,nv,inside,t,ok,size,inc⟩ := a.ready
  have b := growth nd nv inside t g ok
  obtain ⟨c,cl,up⟩ := coeff small
  rw [ite_eq_right (Nat.ne_of_gt pos),Nat.add_zero] at cl
  have u := sMon d ps (F:=fun f => wealth h M + c*min M (total vs (g f)))
    (G:=fun f => wealth h (next f)) (by
      intro f
      have := inc f
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left c
        (show min M (total vs (g f)) ≤ min M (next f-M) by omega)) _) (up _ (step _)))
  rw [sumAdd,sConst,sScale] at u
  unfold Capital
  rw [Nat.mul_add,sScale,Nat.mul_left_comm _ (512*h)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left (512*h) u)
  rw [Nat.mul_add (512*h)]
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans cl (Nat.mul_le_mul_left _ size)))
  have v := Nat.mul_le_mul_left (4*c*(8*h)) b
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans v
    (Nat.le_of_eq (by rw [show 512=4*8*16 by decide]; ac_rfl)))

end Bridge.Clean.Hop.Packing
