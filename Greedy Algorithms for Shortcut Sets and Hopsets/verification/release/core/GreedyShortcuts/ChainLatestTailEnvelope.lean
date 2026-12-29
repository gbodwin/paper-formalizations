import GreedyShortcuts.ChainLatestTailRetirement
import GreedyShortcuts.ChainCandidateThresholds
import GreedyShortcuts.ChainCommonSuffixGain
import GreedyShortcuts.ChainUncoveredExitReactivation

/-! The union of prospective cells over the covered comparison set is
exactly the still-live part above normalized distance two. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset ChainFirst CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem floor_eq_one_of_uncovered_source {s t : V}
    (hst : (s,t) ∈ T.important) (hs : label T.chains s = none) :
    T.endpointFloor s t = 1 := by
  obtain ⟨c,hc⟩ := T.important_covered hst
  simp [endpointFloor,hs,hc]

theorem positive_potential_of_important_distance_drop {H : Finset (V × V)} (e : V × V)
    {s t : V} (hst : (s,t) ∈ T.important)
    (hdrop : T.distance (insert e H) s t < T.distance H s t) :
    T.potential (insert e H) < T.potential H :=
  Finset.sum_lt_sum (fun st _ => T.distance_antitone st.1 st.2 (Finset.subset_insert e H))
    ⟨(s,t),hst,hdrop⟩

/-- A batch of covered-tail edges cannot make a covered label the first
entry from an uncovered source. Covered sources already have the floor
of two on every important pair of distinct labels. -/
theorem covered_tail_batch_distance_ge_truncate_two {H F : Finset (V × V)}
    (hF : ∀ e ∈ F, label T.chains e.1 ≠ none) {s t : V}
    (hst : (s,t) ∈ T.important) :
    min 2 (T.distance H s t) ≤ T.distance (H ∪ F) s t := by
  classical
  have hr := (T.important_spec hst).1
  obtain ⟨c,hc⟩ := T.important_covered hst
  by_cases hs : label T.chains s = none
  · have hf := T.floor_eq_one_of_uncovered_source hst hs
    have hlow := T.endpointFloor_le_distance (H ∪ F) hr
    by_contra hn
    have hsat : T.distance (H ∪ F) s t = T.endpointFloor s t := by
      omega
    have hreach := (T.uncovered_important_saturated_iff_exit_walk hs hst).mp hsat
    have hold := (T.uncovered_important_saturated_iff_exit_walk hs hst).mpr
      (reachable_mono (T.uncoveredTailArc_union_le hF) hreach)
    omega
  · obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp hs
    by_cases heq : d = c
    · subst d
      rw [T.same_chain_saturated H hr hd hc,T.same_chain_saturated (H ∪ F) hr hd hc]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans ((T.endpointFloor_eq_two hd hc heq).symm.trans_le
        (T.endpointFloor_le_distance (H ∪ F) hr))

/-- For any important demand above two, a single comparison with the
latest covered tail already attains distance at most two. -/
theorem latest_comparison_caps_pair_at_two {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) (hfar : 2 < T.distance H s t) :
    ∃ e ∈ T.latestTailChoices H, T.distance (insert e H) s t ≤ 2 := by
  classical
  have hr := (T.important_spec hst).1
  by_cases hs : label T.chains s = none
  · obtain ⟨c,hc⟩ := T.important_covered hst
    obtain ⟨p,hp,_⟩ := T.distance_spec H hr
    obtain ⟨u,i,a,b,hform,hu,hset,_⟩ :=
      T.first_covered_prefix p hp hs (by simp [hc])
    rw [hform] at hp
    obtain ⟨ha,hb⟩ := (allowed_append _ a b).mp hp
    have hsu := T.reachable_from_walk_start hH a ha a.end_mem_support
    have hut := T.reachable_from_walk_start hH b hb b.end_mem_support
    have hcount : T.count a = 1 := by simp [count,hset]
    have hshort := (T.distance_le_walk H hsu a ha).trans_eq hcount
    have he : (u,t) ∈ candidates T.G := by
      refine (mem_candidates T.G _).mpr ⟨?_,hut⟩
      intro h
      change u = t at h
      subst u
      omega
    have hcap := T.insert_entry_suffix_distance_le hH he hsu hst (.nil : DWalk t t)
      (allowed_nil _ _)
    have hnil : T.count (.nil : DWalk t t) = 1 := by simp [count,chainSet,hc]
    rw [hnil] at hcap
    have hnew : T.distance (insert (u,t) H) s t ≤ 2 := by omega
    have hlt : T.distance (insert (u,t) H) s t < T.distance H s t := hnew.trans_lt hfar
    have hp := T.positive_potential_of_important_distance_drop (u,t) hst hlt
    have he' := T.positive_covered_choice hH he (by simp [hc]) hp
    obtain ⟨z,hz,_,hbetter⟩ := T.latest_covered_tail_comparison hH hst he' (by simp [hu]) hlt
    exact ⟨(z,t),hz,hbetter.trans hnew⟩
  · have hunsat : (s,t) ∈ T.unsaturated H := Finset.mem_filter.mpr
      ⟨hst,(T.endpointFloor_le_two s t).trans_lt hfar⟩
    have he := T.unsaturated_legal H hunsat
    have hcap := (T.direct_important_candidate_saturated H he hst).trans_le
      (T.endpointFloor_le_two s t)
    obtain ⟨z,hz,_,hbetter⟩ :=
      T.latest_covered_tail_comparison hH hst hunsat hs (hcap.trans_lt hfar)
    exact ⟨(z,t),hz,hbetter.trans hcap⟩

/-- Installing the whole comparison set reaches the same capped values
as the best single comparison, with the old state still available. -/
theorem latest_comparison_batch_distance {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) :
    T.distance (H ∪ T.latestTailChoices H) s t = min 2 (T.distance H s t) := by
  classical
  apply le_antisymm _ (T.covered_tail_batch_distance_ge_truncate_two
    (fun e he => (Finset.mem_filter.mp he).2.1) hst)
  have hsubOld : H ⊆ H ∪ T.latestTailChoices H := Finset.subset_union_left
  have hmono := T.distance_antitone s t hsubOld
  change T.distance (H ∪ T.latestTailChoices H) s t ≤ T.distance H s t at hmono
  by_cases hfar : 2 < T.distance H s t
  · obtain ⟨e,he,hcap⟩ := T.latest_comparison_caps_pair_at_two hH hst hfar
    have hsub : insert e H ⊆ H ∪ T.latestTailChoices H :=
      Finset.insert_subset (Finset.mem_union_right _ he) Finset.subset_union_left
    exact le_min ((T.distance_antitone s t hsub).trans hcap) hmono
  · exact le_min (hmono.trans (Nat.le_of_not_gt hfar)) hmono

noncomputable def collectiveLatestThresholds (H : Finset (V × V)) (L : ℕ) :
    Finset ((V × V) × ℕ) :=
  (T.latestTailChoices H).biUnion (fun e => T.candidateThresholds H e L)

theorem collective_latest_thresholds_eq {H : Finset (V × V)} (hH : H ⊆ candidates T.G) (L : ℕ) :
    T.collectiveLatestThresholds H L = (T.thresholds H L).filter (fun pk => 2 ≤ pk.2) := by
  classical
  ext pk
  obtain ⟨⟨s,t⟩,j⟩ := pk
  constructor
  · intro hp
    obtain ⟨e,he,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hOld,hNew⟩ := Finset.mem_sdiff.mp hp
    have hmem := (Finset.mem_filter.mp hOld).1
    have hst := (Finset.mem_product.mp hmem).1
    have hnew : T.distance (insert e H) s t ≤ j := Nat.le_of_not_gt
      (fun hd => hNew (Finset.mem_filter.mpr ⟨hmem,hd⟩))
    have hbetween : min 2 (T.distance H s t) ≤ T.distance (insert e H) s t := by
      rw [← Finset.union_singleton]
      apply T.covered_tail_batch_distance_ge_truncate_two _ hst
      intro a ha
      rw [Finset.mem_singleton] at ha
      subst a
      exact (Finset.mem_filter.mp he).2.1
    exact Finset.mem_filter.mpr ⟨hOld,by
      have hlt := (Finset.mem_filter.mp hOld).2
      change j < T.distance H s t at hlt
      omega⟩
  · intro hp
    obtain ⟨hOld,hj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hmem,hd⟩ := Finset.mem_filter.mp hOld
    change j < T.distance H s t at hd
    have hst := (Finset.mem_product.mp hmem).1
    obtain ⟨e,he,hbetter⟩ := T.latest_comparison_caps_pair_at_two hH hst (by omega)
    apply Finset.mem_biUnion.mpr
    exact ⟨e,he,Finset.mem_sdiff.mpr ⟨hOld,fun hn =>
      (Nat.not_lt_of_ge (hbetter.trans hj)) (Finset.mem_filter.mp hn).2⟩⟩

/-- The collective offer has no newly created cells. Different
individual candidates can acquire new cells already in this union. -/
theorem collective_latest_thresholds_antitone {H J : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hJ : J ⊆ candidates T.G) (hHJ : H ⊆ J) (L : ℕ) :
    T.collectiveLatestThresholds J L ⊆ T.collectiveLatestThresholds H L := by
  rw [T.collective_latest_thresholds_eq hH,T.collective_latest_thresholds_eq hJ]
  exact Finset.filter_subset_filter _ (T.thresholds_antitone L hHJ)

/-- Every raw threshold deletion either is in the collective offer or
reaches a first covered entry from an uncovered source at cost one. -/
theorem threshold_deletions_eq_collective_union_first {H J : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hJ : J ⊆ candidates T.G) {L : ℕ} (hL : 2 ≤ L) :
    T.thresholds H L \ T.thresholds J L =
      (T.collectiveLatestThresholds H L \ T.collectiveLatestThresholds J L) ∪
        ((T.uncoveredUnsaturated H \ T.uncoveredUnsaturated J).image (fun st => (st,1))) := by
  classical
  rw [T.collective_latest_thresholds_eq hH,T.collective_latest_thresholds_eq hJ]
  ext pk
  constructor
  · rintro hp
    obtain ⟨⟨s,t⟩,j⟩ := pk
    obtain ⟨hbefore,hafter⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hcell,hold⟩ := Finset.mem_filter.mp hbefore
    have hst := (Finset.mem_product.mp hcell).1
    have hnew : T.distance J s t ≤ j :=
      Nat.le_of_not_gt (fun hh => hafter (Finset.mem_filter.mpr ⟨hcell,hh⟩))
    change j < T.distance H s t at hold
    by_cases hj : 2 ≤ j
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hbefore,hj⟩,fun h => hafter (Finset.mem_filter.mp h).1⟩)
    · obtain ⟨c,hc⟩ := T.important_covered hst
      have hcFloor : 1 ≤ T.endpointFloor s t := by
        unfold endpointFloor
        simpa only [hc,Option.toFinset_some,Finset.card_singleton] using
          (Finset.card_le_card (Finset.subset_union_right (s₁ := (label T.chains s).toFinset)
            (s₂ := ({c} : Finset I))))
      have hlow := hcFloor.trans (T.endpointFloor_le_distance J (T.important_spec hst).1)
      have hj' : j = 1 := by omega
      subst j
      have hs : label T.chains s = none := by
        by_contra h
        obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp h
        by_cases hdc : d = c
        · subst d
          have hh := T.same_chain_saturated H (T.important_spec hst).1 hd hc
          simp [endpointFloor,hd,hc] at hh
          omega
        · have hh := T.endpointFloor_eq_two hd hc hdc
          have hl := T.endpointFloor_le_distance J (T.important_spec hst).1
          omega
      have hf := T.floor_eq_one_of_uncovered_source hst hs
      apply Finset.mem_union_right _
      refine Finset.mem_image.mpr ⟨(s,t),Finset.mem_sdiff.mpr ⟨?_,?_⟩,rfl⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hst,by simpa only [hf] using hold⟩,hs⟩
      · intro hm
        have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        change T.endpointFloor s t < T.distance J s t at hh
        omega
  · intro hp
    rcases Finset.mem_union.mp hp with hhi | hlo
    · obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hhi
      obtain ⟨hold,hj⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_sdiff.mpr ⟨hold,fun hm => ha (Finset.mem_filter.mpr ⟨hm,hj⟩)⟩
    · obtain ⟨⟨s,t⟩,hm,rfl⟩ := Finset.mem_image.mp hlo
      obtain ⟨hu,hnot⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨hunsat,hs⟩ := Finset.mem_filter.mp hu
      obtain ⟨hst,hold⟩ := Finset.mem_filter.mp hunsat
      have hf := T.floor_eq_one_of_uncovered_source hst hs
      have hcell : ((s,t),1) ∈ T.important.product (range L) :=
        Finset.mem_product.mpr ⟨hst,Finset.mem_range.mpr (by omega)⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hcell,by simpa only [hf] using hold⟩,?_⟩
      intro hj
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hst,by simpa only [hf] using (Finset.mem_filter.mp hj).2⟩,hs⟩)

/-- The two accounts split the actual raw drop, including dark-tail
and uncovered-head moves. Above the cutoff two, the raw maximizing
rule can draw from either account on a given round. -/
theorem raw_drop_eq_collective_add_first {H J : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hJ : J ⊆ candidates T.G) (hHJ : H ⊆ J)
    {L : ℕ} (hL : 2 ≤ L) (hstop : T.stopped L H) :
    T.potential H - T.potential J =
      ((T.collectiveLatestThresholds H L).card-(T.collectiveLatestThresholds J L).card) +
        ((T.uncoveredUnsaturated H).card-(T.uncoveredUnsaturated J).card) := by
  classical
  have hstopJ := T.stopped_mono L hHJ hstop
  have hcount : (T.thresholds H L \ T.thresholds J L).card =
      T.potential H - T.potential J := by
    rw [Finset.card_sdiff_of_subset (T.thresholds_antitone L hHJ),
      T.thresholds_card_eq_potential hstop,T.thresholds_card_eq_potential hstopJ]
  have hdis : Disjoint (T.collectiveLatestThresholds H L \ T.collectiveLatestThresholds J L)
      ((T.uncoveredUnsaturated H \ T.uncoveredUnsaturated J).image (fun st => (st,1))) := by
    apply Finset.disjoint_left.mpr
    intro pk hA hB
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hB
    have ha := (Finset.mem_sdiff.mp hA).1
    rw [T.collective_latest_thresholds_eq hH] at ha
    have hj := (Finset.mem_filter.mp ha).2
    omega
  rw [← hcount,T.threshold_deletions_eq_collective_union_first hH hJ hL,
    Finset.card_union_of_disjoint hdis,
    Finset.card_sdiff_of_subset (T.collective_latest_thresholds_antitone hH hJ hHJ L),
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
    Finset.card_sdiff_of_subset (T.uncoveredUnsaturated_antitone hHJ)]

end GreedyShortcuts.ChainDistance.Context
