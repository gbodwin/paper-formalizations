import OnlineReachabilityPreservers.CedarBound

/-! A plane with a quadratic form separating every two parameters. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hazel
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {K : Type*} [Field K]

def norm (r : K) (u : K × K) := u.1^2 - r*u.2^2

theorem positive {r : K} (ns : ¬ IsSquare r) {x w : K × K} (ne : x ≠ w) :
    norm r (x-w) ≠ 0 := by
  simp only [norm,Prod.fst_sub,Prod.snd_sub]
  intro h
  by_cases e : x.2 = w.2
  · rw [e,sub_self] at h
    simp at h
    exact ne (Prod.ext (sub_eq_zero.mp h) e)
  apply ns
  refine ⟨(x.1-w.1)/(x.2-w.2),?_⟩
  rw [← sq, div_pow]
  exact (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr e))).mpr (sub_eq_zero.mp h).symm

theorem available (q : ℕ) [Fact (Nat.Prime q)] (odd : 2 < q) :
    ∃ r : ZMod q, ¬IsSquare r := by
  apply FiniteField.exists_nonsquare
  rw [ringChar.eq (ZMod q) q]
  exact odd.ne'

end OnlineReachabilityPreservers.Hazel
