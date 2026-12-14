import OnlineReachabilityPreservers.CascadeCleaning

/-! A necessary separation of two tails. The upper tail counts
only length beyond six times the lower threshold. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset SharedBins
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

theorem quantile (rows : Fin p → List (Fin n)) {L r s : ℕ}
    (charge : r < listLengthExcess rows L)
    (spread : ∀ x, L ≤ x → r+s < below rows L x + listLengthExcess rows (6*x)) :
    ∃ x, L < x ∧ r < below rows L (x+1) ∧ s < listLengthExcess rows (6*x) := by
  have existsCut : ∃ x, r < below rows L (x+1) := by
    refine ⟨mass rows,?_⟩
    have all : univ.filter (fun i => (rows i).length < mass rows + 1) = univ := by
      apply filter_true_of_mem
      intro i m
      exact Nat.lt_succ_of_le (single_le_sum (f := fun j => (rows j).length) (fun _ _ => Nat.zero_le _) m)
    rwa [below,all]
  let x := Nat.find existsCut
  have cut : r < below rows L (x+1) := Nat.find_spec existsCut
  have start : L < x := by
    by_contra! bad
    have zero : below rows L (x+1) = 0 := sum_eq_zero fun i m =>
      Nat.sub_eq_zero_of_le (by have := (mem_filter.mp m).2; omega)
    omega
  have first : below rows L x ≤ r := by
    by_contra! h
    have e : (x-1)+1 = x := by omega
    have : x ≤ x-1 := Nat.find_min' existsCut (by rwa [e])
    omega
  have := spread x start.le
  exact ⟨x,start,cut,by omega⟩

theorem separation (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (failure : ¬ Result n p k (mass rows)) :
    let M := mass rows
    let L := 4*M/p
    let T := listLengthExcess rows L
    8*max n p < M ∧ 7*M < 15*T ∧
    ∀ r s : ℕ, 83*M + 180*(r+s) ≤ 180*T →
      ∃ x, L < x ∧ r < below rows L (x+1) ∧ s < listLengthExcess rows (6*x) := by
  let M := mass rows
  let L := 4*M/p
  have high : 8*max n p < M := by
    by_contra h
    exact failure (indexed ss free two hn hp dense long (fun a => (h a).elim))
  have large : 7*M < 15*listLengthExcess rows L := by
    by_contra! small
    exact failure (regularization_list_frozen_of_small_length_excess (half := false) rows ss free
      (by simp) hn hp dense long small)
  refine ⟨high,large,?_⟩
  intro r s budget
  apply quantile rows (by dsimp only [L,M] at *; omega)
  intro x start
  by_contra! loss
  have h := balance rows start
  apply failure
  apply interval ss free hn hp dense (by unfold M at high; omega) (above rows x) x
    (fun _ m => (mem_filter.mp m).2)
  omega

theorem two_tails (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (failure : ¬ Result n p k (mass rows)) :
    let L := 4*mass rows/p
    ∃ x, L < x ∧ mass rows < 360*below rows L (x+1) ∧
      mass rows < 360*listLengthExcess rows (6*x) := by
  obtain ⟨_,large,pair⟩ := separation ss free two hn hp dense long failure
  obtain ⟨x,gt,left,right⟩ := pair (mass rows/360) (mass rows/360) (by omega)
  exact ⟨x,gt,by omega,by omega⟩

end OnlineReachabilityPreservers.Cascade
