import Density27
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


theorem rounding21 {p : ℕ} (hl : 2≤l)
    (h : F.modulus≤Fintype.card (Label F)*D) (s : F.modulus=Nat.sqrt p) :
    (2*l+1)*F.modulus^2 ≤ (2*l+1)*p ∧
    2*l*F.modulus^3 ≤ (Finset.univ.image (both21 F F)).card*D ∧
    p^2*F.modulus^4 ≤ (candidates F).card*D^2*(F.modulus+1)^4 := by
  obtain ⟨a,_,b⟩ := doubleBounds F hl h
  have c : F.modulus^2≤p := by rw [s,pow_two];exact Nat.sqrt_le _
  have e : p≤(F.modulus+1)^2 := by rw [s,pow_two];exact (Nat.lt_succ_sqrt p).le
  refine ⟨Nat.mul_le_mul_left _ c,a,?_⟩
  calc
    _ ≤ ((F.modulus+1)^2)^2*F.modulus^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _)
    _ = (F.modulus^2)^2*(F.modulus+1)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ b

end Tower
end
