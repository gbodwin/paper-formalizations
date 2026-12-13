import OnlineReachabilityPreservers.ReturnClean

/-! Original-average cleaning at any half cutoff of at least six. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ}

theorem regularization_list_frozen_half_cover (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 11*n*(h+6) ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    {w : Fin n → ℕ} {fee : Fin p × Fin n → ℕ} {quota : ℕ} (pos : 0 < quota)
    {A : Finset (Fin p × Fin n)} (cov : Covers rows h A w fee quota)
    (budget : Affordable n p (∑ i, (rows i).length) h (∑ x, w x) ((∑ t, fee t) + A.card * quota) quota) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have tall : n ≤ ∑ i, (rows i).length := by
    have := (Nat.le_mul_of_pos_right (11*n) (by omega : 0 < h+6)).trans dense
    omega
  by_cases low : (∑ i, (rows i).length) ≤ 8*p
  · obtain ⟨v,hv,q,hq,clean,simple,full,share,upper,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free (by omega) hn hp tall long (by omega)
    exact ⟨v,hv,q,hq,clean,simple,full.halfFree,by omega,upper,caps⟩
  obtain ⟨kept,sub,share,ok⟩ := purge_of_cover rows ss large free hn hp dense (by omega) pos cov budget
  exact half_frozen (h := h) rows kept ss (by omega) (by omega) free hn hp
    tall long sub share ok

theorem regularization_list_frozen_half_cover_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4))
    (hn : 0 < n) (hp : 0 < p) (dense : 11*n*(h+6) ≤ ∑ i, (rows i).length)
    {w : Fin n → ℕ} {fee : Fin p × Fin n → ℕ} {quota : ℕ} (pos : 0 < quota)
    {A : Finset (Fin p × Fin n)} (cov : Covers rows h A w fee quota)
    (budget : Affordable n p (∑ i, (rows i).length) h (∑ x, w x) ((∑ t, fee t) + A.card * quota) quota) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 294*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have tall : n ≤ ∑ i, (rows i).length := by
    have := (Nat.le_mul_of_pos_right (11*n) (by omega : 0 < h+6)).trans dense
    omega
  exact regularization_list_frozen_distinct_of_indexed (half := true) (k := h+4)
    rows distinct ne ss free (by omega) hn hp tall (by decide)
    (fun long => regularization_list_frozen_half_cover rows ss large free hn hp dense long pos cov budget)

end OnlineReachabilityPreservers.Detour.Interior
