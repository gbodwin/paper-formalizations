import OnlineReachabilityPreservers.PeakCharge

/-! Choose a common offset using the total number of missing comparisons. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {W : ℕ}

theorem bound (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    ∑ z, residual (span rows z) univ ≤ Nat.sqrt (2*n*(missed rows).card) := by
  apply Nat.le_sqrt'.mpr
  have h := sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset (Fin n))
    (fun _ => 1) (fun z => residual (span rows z) univ)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  exact (h.trans (Nat.mul_le_mul_left n (sum_sq one free))).trans_eq (by ring)

theorem select (nd : ∀ i, (rows i).Nodup)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) (pos : 0 < W) :
    ∃ r : Fin W, W*(∑ i, (lost rows r i).card) ≤
      2*n*W + (∑ i, (rows i).length) + Nat.sqrt (2*n*(missed rows).card) := by
  let cost (r : Fin W) := ∑ i, (lost rows r i).card
  obtain ⟨r,_,low⟩ := exists_min_image univ cost ⟨⟨0,pos⟩,mem_univ _⟩
  refine ⟨r,le_trans ?_ ((charge nd pos).trans (Nat.add_le_add_left (bound one free) _))⟩
  have h := sum_le_sum low
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
  exact h

end OnlineReachabilityPreservers.PeakCount
