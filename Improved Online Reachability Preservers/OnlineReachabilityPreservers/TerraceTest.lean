import OnlineReachabilityPreservers.TerraceTally

/-! The sublist test has a numerical form using only the original
lengths and their frequencies at individual vertices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Terrace
open Finset SharedBins
variable {p n k : ℕ} {rows : Fin p → List (Fin n)}

def score (rows : Fin p → List (Fin n)) :=
  ∑ v, tally (152*n) (48*mass rows) (label rows) (hits rows v)

theorem incidences (ss : ∀ i, (rows i).Nodup) :
    ∑ v, (hits rows v).card = mass rows := by
  rw [hits,sum_occurrences]
  exact sum_congr rfl fun i _ => List.toFinset_card_of_nodup (ss i)

theorem fit_of_score (ss : ∀ i, (rows i).Nodup)
    (h : score rows < 97*mass rows*n) : Fits rows := by
  choose s key using fun v => choose (152*n) (48*mass rows) (label rows) (hits rows v)
  let cut i := (rows i).filter fun v => decide (label rows i ∈ s v)
  have sub (i) : (cut i).Sublist (rows i) := List.filter_sublist
  have eq (v) : (hits rows v).filter (fun i => label rows i ∈ s v) = hits cut v := by
    ext i
    simp [hits,mem_occurrences,cut]
  have pay (v) : 48*mass rows*((hits cut v).image (label rows)).card + 152*n*(hits rows v).card ≤
      tally (152*n) (48*mass rows) (label rows) (hits rows v) + 152*n*(hits cut v).card := by
    have t := key v
    dsimp only at t
    rwa [eq] at t
  have all := sum_le_sum (s := univ) fun v _ => pay v
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    incidences ss,incidences (rows := cut) (fun i => (sub i).nodup (ss i))] at all
  refine ⟨cut,sub,?_⟩
  unfold score at h
  unfold loadSum
  nlinarith only [all,h]

theorem score_of_fit (ss : ∀ i, (rows i).Nodup) (h : Fits rows) :
    score rows < 97*mass rows*n := by
  obtain ⟨cut,sub,margin⟩ := h
  let s v := (hits cut v).image (label rows)
  have pay (v) : tally (152*n) (48*mass rows) (label rows) (hits rows v) + 152*n*(hits cut v).card ≤
      48*mass rows*(s v).card + 152*n*(hits rows v).card := by
    let rest := (hits rows v).filter fun i => label rows i ∉ s v
    have enough : rest.card + (hits cut v).card ≤ (hits rows v).card := by
      rw [← card_union_of_disjoint (show Disjoint rest (hits cut v) from
        disjoint_left.mpr fun i h m => (mem_filter.mp h).2 (mem_image_of_mem _ m))]
      refine card_le_card (union_subset (filter_subset ..) ?_)
      intro i m
      have hv := mem_occurrences.mp m
      have on : v ∈ (rows i).toFinset :=
        List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp hv))
      exact mem_occurrences.mpr on
    have bound := tally_le (152*n) (48*mass rows) (label rows) (hits rows v) (s v)
    have scaled := Nat.mul_le_mul_left (152*n) enough
    rw [mul_add] at scaled
    unfold rest at scaled
    omega
  have all := sum_le_sum (s := univ) fun v _ => pay v
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    incidences ss,incidences (rows := cut) (fun i => (sub i).nodup (ss i))] at all
  unfold s at all
  unfold loadSum at margin
  unfold score
  nlinarith only [all,margin]

theorem test (ss : ∀ i, (rows i).Nodup) :
    Fits rows ↔ score rows < 97*mass rows*n := ⟨score_of_fit ss,fit_of_score ss⟩

def outside (rows : Fin p → List (Fin n)) (s : Fin n → Finset ℕ) :=
  ∑ v, ((hits rows v).filter fun i => label rows i ∉ s v).card

theorem two (ss : ∀ i, (rows i).Nodup)
    (s : Fin n → Finset ℕ) (few : (∑ v, (s v).card) ≤ 2*n)
    (rare : 152*outside rows s < mass rows) (hn : 0 < n) : Fits rows := by
  apply fit_of_score ss
  have h := sum_le_sum (s := univ) fun v _ =>
    tally_le (152*n) (48*mass rows) (label rows) (hits rows v) (s v)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  unfold score
  unfold outside at rare
  nlinarith only [h,Nat.mul_le_mul_left (48*mass rows) few,Nat.mul_lt_mul_of_pos_left rare hn]

theorem failure (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (SourceAudit.BeforeIn rows) k) (hk : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ mass rows) (long : p ≤ mass rows)
    (fail : ¬ Result n p k (mass rows)) :
    97*mass rows*n ≤ score rows ∧ ∀ s : Fin n → Finset ℕ,
      (∑ v, (s v).card) ≤ 2*n → mass rows ≤ 152*outside rows s := by
  have no : ¬ Fits rows := fun fit => fail (indexed ss free hk hn hp dense long (fun _ => fit))
  exact ⟨le_of_not_gt fun h => no (fit_of_score ss h),
    fun s few => le_of_not_gt fun rare => no (two ss s few rare hn)⟩

end OnlineReachabilityPreservers.Terrace
