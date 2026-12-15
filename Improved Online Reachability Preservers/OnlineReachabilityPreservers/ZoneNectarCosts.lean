import OnlineReachabilityPreservers.ZoneNectarRound

/-! Absorb the dimension-dependent constants without any loss depending on the two budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}


private theorem overhead (h : ℕ) : 2*h ≤ 2^h := by
  induction h with
  | zero => decide
  | succ i ih =>
    rw [pow_succ]
    by_cases e : i = 0
    · subst i; decide
    omega

private theorem fits {u v : ℕ} (room : h*h ≤ u)
    (mass : M^(u+v+h) ≤ b^(v+h)*a^(u+h)) : Prism.Fits b a M h u v := by
  let l := u+v+h
  have small : (2*h)^h ≤ 2^l := by
    exact (Nat.pow_le_pow_left (overhead h) h).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by unfold l;omega))
  change (2*h)^h*(3*M)^l ≤ 8^l*b^(v+h)*a^(u+h)
  rw [mul_pow 3,← mul_assoc,mul_assoc (8^l)]
  refine Nat.mul_le_mul ?_ mass
  exact (Nat.mul_le_mul_right _ small).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _)

theorem costs (pos : 0 < h)
    (norm : M^((h+1)^2+1) ≤ (b^2)^(h+1)*a^(h*(h+1)))
    (width : M^(h+3) ≤ b^2*a^(h+2)) : Prism.Test b a M := by
  refine ⟨h,pos,fits le_rfl ?_,fits (by nlinarith) ?_⟩
  · convert norm using 1
    · ring
    · rw [← pow_mul]; ring
  convert Nat.pow_le_pow_left width h using 1
  · rw [← pow_mul];ring
  · rw [mul_pow,← pow_mul,← pow_mul];ring


end OnlineReachabilityPreservers.Nectar
