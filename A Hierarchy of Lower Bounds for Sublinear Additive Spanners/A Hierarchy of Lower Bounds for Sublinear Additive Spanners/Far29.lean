import Switch29
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

namespace Drift
variable {s N m : ℕ}

def distant (t N : ℕ) := ∃ x y n, Walk (H F t) x y n ∧
  ∀ j, Walk (H F t) x y j → N<j

theorem far (hl : 2≤l) (ht : 0<t) (a b : Label F) (g : b.val.val<a.val.val)
    (hs : ∀ c : Label F, c.val.val ≤ s) (room : 2*((N+1)*s)≤F.modulus) :
    distant F t N := by
  let z := a.val.val-b.val.val
  have p : 0<z := by unfold z;omega
  have q : z≤s := by unfold z;have := hs a;omega
  let j := N*s/z+1
  have f : N*s<j*z ∧ j*z≤(N+1)*s := by
    have := Nat.mod_lt (N*s) p
    have w := Nat.div_add_mod (N*s) z
    unfold j
    rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm (N*s/z)]
    omega
  have f' : j*z < F.modulus := by omega
  obtain ⟨n,p⟩ := repeated F hl ht ⟨0,by omega⟩ a b g j f'
  refine ⟨_,_,_,p,fun i w => ?_⟩
  have h := slow F F (ports F) hs (Cyl.readWay w)
  change circ F.modulus (j*z) ≤ circ F.modulus 0+i*s at h
  unfold circ at h
  by_contra! e
  have := Nat.mul_le_mul_right s e
  omega

theorem family (hl : 2≤l) (hh : 0<h) (hm : 1<m) (u : (l+2)^(2*h+3)≤m)
    (room : 2*(N+1)*((l+1)^h*(h+2))≤m) :
    distant (Radix.dense hl u) (2*l-1) N := by
  let A := Radix.dense hl u
  have c : 1<Fintype.card (Label A) := by
    rw [show Fintype.card (Label A)=_ from Radix.count hl u]
    exact one_lt_pow₀ hm (by omega)
  obtain ⟨a,b,g⟩ := Fintype.one_lt_card_iff.mp c
  have ne : a.val.val≠b.val.val := fun e => g (Subtype.ext (Fin.ext e))
  let S := ((l+1)*m)^h*((h+2)*m^2)
  have w : ∀ c : Label A, c.val.val ≤ S := by
    intro x
    obtain ⟨v,q⟩ := x.property
    rw [q];exact (Radix.bounds v (by omega) l h).2.le
  have r : 2*((N+1)*S) ≤ A.modulus := calc
    _ = 2*(N+1)*((l+1)^h*(h+2))*(m^h*m^2) := by unfold S;rw [mul_pow];ring
    _ ≤ m*(m^h*m^2) := Nat.mul_le_mul_right _ room
    _ = m^(h+3) := by ring
  rcases lt_or_gt_of_ne ne with e|e
  · exact far A hl (by omega) b a e w r
  exact far A hl (by omega) a b e w r
end Drift
end Tower
end
