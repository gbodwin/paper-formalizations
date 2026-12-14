import OnlineReachabilityPreservers.CascadeBand
import OnlineReachabilityPreservers.FrozenDistinctCleaning
import OnlineReachabilityPreservers.LocalFrozenLowMass

/-! Full exclusion at the starting averages, for a band at any location.
The excess below the band and the overshoot beyond it may be nonzero. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset SharedBins
variable {n p k : ℕ} {rows : Fin p → List (Fin n)}

def below (rows : Fin p → List (Fin n)) (L x : ℕ) :=
  ∑ i ∈ univ.filter (fun i => (rows i).length < x), ((rows i).length-L)

def above (rows : Fin p → List (Fin n)) (x : ℕ) :=
  univ.filter fun i => x ≤ (rows i).length

theorem balance (rows : Fin p → List (Fin n)) {L x : ℕ} (start : L ≤ x) :
    listLengthExcess rows L + (above rows x).card*L =
      below rows L x + listLengthExcess rows (6*x) + capped rows (above rows x) (6*x) := by
  have cnt : (above rows x).card*L = ∑ _ ∈ above rows x, L := by simp
  rw [cnt]
  unfold below listLengthExcess capped above
  simp only [sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

theorem interval (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (high : 8*p < mass rows)
    (I : Finset (Fin p)) (x : ℕ) (low : ∀ i ∈ I, x ≤ (rows i).length)
    (pay : 83*mass rows+180*(I.card*(4*mass rows/p)) ≤ 180*capped rows I (6*x)) :
    Result n p k (mass rows) := by
  have upper : (∑ i ∈ I, (rows i).length) ≤ mass rows := sum_le_sum_of_subset (subset_univ _)
  have cap : capped rows I (6*x) ≤ mass rows :=
    (sum_le_sum (fun i _ => min_le_right _ _)).trans upper
  have pos : 0 < I.card := by
    by_contra! h
    have := card_eq_zero.mp (by omega : I.card = 0)
    subst I
    have zero : capped rows ∅ (6*x) = 0 := by simp [capped]
    omega
  obtain ⟨pq,room,large⟩ := width hp high rfl pos (by omega)
  exact select ss free hn hp dense high I _ pq room
    (band (fun i => (rows i).length) I x _ pos low pay upper large)

def Fits (rows : Fin p → List (Fin n)) : Prop :=
  let L := 4*mass rows/p
  ∃ x, L ≤ x ∧ 180*(below rows L x + listLengthExcess rows (6*x)) ≤ mass rows

theorem indexed (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (fit : 8*max n p < mass rows → Fits rows) : Result n p k (mass rows) := by
  rcases le_or_gt (mass rows) (8*max n p) with h|h
  · obtain ⟨v,hv,t,ht,out,nd,ok,lo,up,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree two hn hp dense long h
    exact ⟨v,hv,t,ht,out,nd,ok,lo.trans (Nat.mul_le_mul_right _ (by decide)),up,caps⟩
  by_cases small : 15*listLengthExcess rows (4*mass rows/p) ≤ 7*mass rows
  · exact regularization_list_frozen_of_small_length_excess (half := false) rows ss free
      (by simp) hn hp dense long small
  obtain ⟨x,start,cost⟩ := fit h
  have := balance rows start
  exact interval ss free hn hp dense (by omega) (above rows x) x
    (fun _ m => (mem_filter.mp m).2) (by omega)

theorem literal (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows)
    (fit : 8*max n p < mass rows → Fits rows) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
      Function.Injective out ∧ (∀ i, out i ≠ []) ∧
      (∀ i, (out i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn out) k ∧
      mass rows ≤ 104*mass out ∧ mass out ≤ mass rows ∧ frozenListCaps n p (mass rows) out :=
  regularization_list_frozen_distinct_of_indexed (half := false) rows distinct ne ss free two hn hp dense
    (by decide) (fun long => indexed ss free two hn hp dense long fit)

end OnlineReachabilityPreservers.Cascade
