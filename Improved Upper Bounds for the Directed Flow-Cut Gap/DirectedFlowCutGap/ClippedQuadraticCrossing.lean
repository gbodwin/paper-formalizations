import DirectedFlowCutGap.ClippedQuadraticThreshold

/-! The upper-tail crossing exists among the retained values whenever
the total weight is enough to reach the reciprocal of the rate. -/
namespace DirectedFlowCutGap.ClippedQuadraticThreshold

open scoped BigOperators

theorem exists_tail_crossing {ι : Type} (K : Finset ι) (live : K.Nonempty)
    (q : ι → ℝ) {rate : ℝ} (enough : 1 ≤ rate * (∑ e ∈ K, q e)) :
    ∃ e ∈ K, rate * (∑ x ∈ K.filter (fun x => q e < q x), q x) ≤ 1 ∧
      1 ≤ rate * (∑ x ∈ K.filter (fun x => q e ≤ q x), q x) := by
  classical
  let weights := K.image q
  let affordable := weights.filter fun t => 1 ≤ rate * (∑ e ∈ K.filter (fun e => t ≤ q e), q e)
  have weightsLive : weights.Nonempty := live.image q
  let first := weights.min' weightsLive
  have firstMem : first ∈ weights := Finset.min'_mem _ _
  have firstFilter : K.filter (fun e => first ≤ q e) = K := by
    apply Finset.filter_eq_self.mpr
    intro e member
    exact Finset.min'_le weights (q e) (Finset.mem_image.mpr ⟨e,member,rfl⟩)
  have affordableLive : affordable.Nonempty :=
    ⟨first,Finset.mem_filter.mpr ⟨firstMem,by rwa [firstFilter]⟩⟩
  let t := affordable.max' affordableLive
  have tMem : t ∈ affordable := Finset.max'_mem _ _
  obtain ⟨candidate, candidateMem, weight⟩ := Finset.mem_image.mp (Finset.mem_filter.mp tMem).1
  refine ⟨candidate,candidateMem,?_⟩
  rw [weight]
  refine ⟨?_,(Finset.mem_filter.mp tMem).2⟩
  by_contra! exceeds
  let higher := weights.filter fun x => t < x
  have higherLive : higher.Nonempty := by
    by_contra! absent
    have none : K.filter (fun e => t < q e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e member
      obtain ⟨present,above⟩ := Finset.mem_filter.mp member
      have witness : q e ∈ higher :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,present,rfl⟩,above⟩
      simp [absent] at witness
    rw [none,Finset.sum_empty,mul_zero] at exceeds
    norm_num at exceeds
  let u := higher.min' higherLive
  have uMem : u ∈ higher := Finset.min'_mem _ _
  obtain ⟨uWeight,tBelow⟩ := Finset.mem_filter.mp uMem
  have same : K.filter (fun e => u ≤ q e) = K.filter (fun e => t < q e) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨present, above⟩
      exact ⟨present,tBelow.trans_le above⟩
    · rintro ⟨present, above⟩
      exact ⟨present,Finset.min'_le higher (q e)
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,present,rfl⟩,above⟩)⟩
  have uAffordable : u ∈ affordable :=
    Finset.mem_filter.mpr ⟨uWeight,by rw [same]; exact exceeds.le⟩
  exact (not_lt_of_ge (Finset.le_max' affordable u uAffordable)) tBelow

theorem exists_score_maximizer {ι : Type} (K : Finset ι) (live : K.Nonempty)
    (q : ι → ℝ) {rate : ℝ} (rateNonneg : 0 ≤ rate) (weights : ∀ e ∈ K, 0 ≤ q e)
    (enough : 1 ≤ rate * (∑ e ∈ K, q e)) :
    ∃ e ∈ K, ∀ t, score K q rate t ≤ score K q rate (q e) := by
  obtain ⟨e, member, strict, weak⟩ := exists_tail_crossing K live q enough
  exact ⟨e,member,score_le_of_tail_crossing K q rateNonneg weights strict weak⟩

end DirectedFlowCutGap.ClippedQuadraticThreshold
