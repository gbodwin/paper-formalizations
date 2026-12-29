import GreedyShortcuts.ChainLatestTailMoment
import GreedyShortcuts.ChainPhaseRecharge
import GreedyShortcuts.ChainUncoveredExitReactivation

/-! Actual maximizing insertions spend distinct latest-tail pairs when
both endpoints are covered, and when a covered tail has a sole retiring exit. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset ChainFirst

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- A positive covered-to-covered maximizer belongs to the comparison
set used in the latest-tail moment, for every maximizing tie. -/
theorem maximizing_covered_edge_latest {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u v : V} (he : (u,v) ∈ candidates T.G)
    (hu : label T.chains u ≠ none) (hv : label T.chains v ≠ none)
    (hpos : T.potential (insert (u,v) H) < T.potential H)
    (hmax : ∀ f ∈ candidates T.G, T.potential (insert (u,v) H) ≤ T.potential (insert f H)) :
    (u,v) ∈ T.latestTailChoices H := by
  classical
  have hunsat := T.positive_covered_choice hH he hv hpos
  have huv := ((mem_candidates T.G _).mp he).2
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hu
  obtain ⟨z,hz,huz,hzv,hlast⟩ := T.exists_latest_covered_tail hc huv
  have hze : (z,v) ∈ candidates T.G := by
    refine (mem_candidates T.G _).mpr ⟨?_,hzv⟩
    intro heq
    change z = v at heq
    subst z
    have hs := T.same_chain_saturated H huv hc hz
    exact (Nat.ne_of_lt (Finset.mem_filter.mp hunsat).2) hs.symm
  have heq := T.max_choice_no_later_covered_tail hH he hpos hmax hc hz huz hze
  refine Finset.mem_filter.mpr ⟨hunsat,hu,?_⟩
  intro w hw hwv
  exact heq ▸ hlast w (hw.trans hc) hwv

theorem maximizing_covered_edge_retires_latest {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {u v : V} (he : (u,v) ∈ candidates T.G)
    (hu : label T.chains u ≠ none) (hv : label T.chains v ≠ none)
    (hpos : T.potential (insert (u,v) H) < T.potential H)
    (hmax : ∀ f ∈ candidates T.G, T.potential (insert (u,v) H) ≤ T.potential (insert f H)) :
    (u,v) ∈ T.latestTailChoices H \ T.latestTailChoices (insert (u,v) H) := by
  classical
  refine Finset.mem_sdiff.mpr ⟨T.maximizing_covered_edge_latest hH he hu hv hpos hmax,?_⟩
  intro hm
  have hb := (Finset.mem_filter.mp hm).1
  have hf := T.direct_important_candidate_saturated H he (Finset.mem_filter.mp hb).1
  exact (Nat.ne_of_lt (Finset.mem_filter.mp hb).2) hf.symm

/-- The actual insertion may land at an uncovered head. A sole retiring
exit is a covered-head replacement with exactly the same important distances. -/
theorem maximizing_sole_exit_retires_latest {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {u y w : V} (he : (u,y) ∈ candidates T.G)
    (hu : label T.chains u ≠ none) (hy : label T.chains y = none)
    (hone : T.retiringExits H (u,y) = {(u,w)})
    (hpos : T.potential (insert (u,y) H) < T.potential H)
    (hmax : ∀ f ∈ candidates T.G, T.potential (insert (u,y) H) ≤ T.potential (insert f H)) :
    (u,w) ∈ T.latestTailChoices H \ T.latestTailChoices (insert (u,y) H) := by
  classical
  have hw : (u,w) ∈ T.retiringExits H (u,y) := hone ▸ Finset.mem_singleton_self _
  have hf := (Finset.mem_filter.mp hw).1
  have hsame := T.unique_retiringExit_maximizer hH he hy hone hmax
  have hp : T.potential (insert (u,w) H) = T.potential (insert (u,y) H) :=
    Finset.sum_congr rfl hsame
  have hm := T.maximizing_covered_edge_latest hH hf hu (T.retiringExit_has_covered_head hw)
    (hp.trans_lt hpos) (fun f hf => hp.trans_le (hmax f hf))
  refine Finset.mem_sdiff.mpr ⟨hm,?_⟩
  intro hm'
  have hb := (Finset.mem_filter.mp hm').1
  have hi := (Finset.mem_filter.mp hb).1
  have hd := (hsame (u,w) hi).symm.trans (T.direct_important_candidate_saturated H hf hi)
  exact (Nat.ne_of_lt (Finset.mem_filter.mp hb).2) hd.symm

private theorem nonempty_deletion_budget {α : Type*} [DecidableEq α]
    (F : ℕ → Finset α) (hanti : Antitone F)
    (r : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.range r)
    (hspent : ∀ i ∈ B, (F i \ F (i+1)).Nonempty) :
    B.card + (F r).card ≤ (F 0).card := by
  classical
  have hsum : B.card ≤ ∑ i ∈ Finset.range r, (F i \ F (i+1)).card := by
    calc
      _ = ∑ _i ∈ B, 1 := by simp
      _ ≤ ∑ i ∈ B, (F i \ F (i+1)).card :=
        Finset.sum_le_sum (fun i hi => Finset.card_pos.mpr (hspent i hi))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => Nat.zero_le _)
  rw [total_deletions F hanti] at hsum
  have hle := Finset.card_le_card (hanti (Nat.zero_le r))
  omega

/-- Each selected round with a genuine retirement draws one unit from
the initial comparison set. Skipped rounds may be any monotone extensions. -/
theorem latest_retirement_budget (H : ℕ → Finset (V × V)) (hmono : Monotone H)
    (r : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.range r)
    (hspent : ∀ i ∈ B, (T.latestTailChoices (H i) \ T.latestTailChoices (H (i+1))).Nonempty) :
    B.card + (T.latestTailChoices (H r)).card ≤ (T.latestTailChoices (H 0)).card :=
  nonempty_deletion_budget (fun i => T.latestTailChoices (H i))
    (fun _ _ h => T.latestTailChoices_antitone (hmono h)) r B hB hspent

/-- A subsequence of actual positive maximizing steps spends distinct
latest-tail choices whenever its tail is covered and either the head is
covered or there is exactly one retiring exit. -/
theorem maximizing_covered_steps_latest_budget (H : ℕ → Finset (V × V))
    (hmono : Monotone H) (r : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.range r)
    (hstep : ∀ i ∈ B, H i ⊆ candidates T.G ∧
      ∃ u v, (u,v) ∈ candidates T.G ∧
        H (i+1) = insert (u,v) (H i) ∧
        T.potential (H (i+1)) < T.potential (H i) ∧
        (∀ f ∈ candidates T.G, T.potential (H (i+1)) ≤ T.potential (insert f (H i))) ∧
        label T.chains u ≠ none ∧
        (label T.chains v ≠ none ∨
          label T.chains v = none ∧ ∃ w, T.retiringExits (H i) (u,v) = {(u,w)})) :
    B.card + (T.latestTailChoices (H r)).card ≤ (T.latestTailChoices (H 0)).card := by
  apply T.latest_retirement_budget H hmono r B hB
  intro i hi
  obtain ⟨hH,u,v,he,hnext,hpos,hmax,hu,hend⟩ := hstep i hi
  rw [hnext] at hpos hmax ⊢
  rcases hend with hv | ⟨hv,w,hexit⟩
  · exact ⟨_,T.maximizing_covered_edge_retires_latest hH he hu hv hpos hmax⟩
  · exact ⟨_,T.maximizing_sole_exit_retires_latest hH he hu hv hexit hpos hmax⟩

/-- An uncovered tail spends a previously unsaturated first-entry demand
in its own row, including when the inserted head is also uncovered. -/
theorem positive_uncovered_tail_retires_first {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {u v : V} (he : (u,v) ∈ candidates T.G)
    (hu : label T.chains u = none)
    (hpos : T.potential (insert (u,v) H) < T.potential H) :
    (T.uncoveredUnsaturated H \ T.uncoveredUnsaturated (insert (u,v) H)).Nonempty := by
  obtain ⟨w,hw,hfloor⟩ := T.positive_choice_new_saturation hH he hpos
  refine ⟨(u,w),Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hw,hu⟩,?_⟩⟩
  intro hnew
  exact (Nat.ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hnew).1).2) hfloor.symm

/-- One joint budget covers all positive uncovered-tail steps and the
selected covered-tail steps with a covered head or a sole retiring exit.
The two accounts use disjoint source rows. -/
theorem maximizing_steps_latest_or_first_budget (H : ℕ → Finset (V × V))
    (hmono : Monotone H) (r : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.range r)
    (hstep : ∀ i ∈ B, H i ⊆ candidates T.G ∧
      ∃ u v, (u,v) ∈ candidates T.G ∧
        H (i+1) = insert (u,v) (H i) ∧
        T.potential (H (i+1)) < T.potential (H i) ∧
        (∀ f ∈ candidates T.G, T.potential (H (i+1)) ≤ T.potential (insert f (H i))) ∧
        (label T.chains u = none ∨ label T.chains v ≠ none ∨
          ∃ w, T.retiringExits (H i) (u,v) = {(u,w)})) :
    B.card + (T.latestTailChoices (H r)).card + (T.uncoveredUnsaturated (H r)).card ≤
        (T.latestTailChoices (H 0)).card + (T.uncoveredUnsaturated (H 0)).card := by
  classical
  let F := fun i => T.latestTailChoices (H i) ∪ T.uncoveredUnsaturated (H i)
  have hanti : Antitone F := fun _ _ h => Finset.union_subset_union
    (T.latestTailChoices_antitone (hmono h)) (T.uncoveredUnsaturated_antitone (hmono h))
  have hcount (i : ℕ) : (F i).card =
      (T.latestTailChoices (H i)).card+(T.uncoveredUnsaturated (H i)).card := by
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro e hl hu
    exact (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hu).2
  have hspent (i : ℕ) (hi : i ∈ B) : (F i \ F (i+1)).Nonempty := by
    obtain ⟨hH,u,v,he,hnext,hpos,hmax,hmode⟩ := hstep i hi
    rw [hnext] at hpos hmax
    obtain ⟨p,ho,hn⟩ : ∃ p : V × V, p ∈ F i ∧ p ∉ F (i+1) := by
      by_cases hu : label T.chains u = none
      · obtain ⟨p,hp⟩ := T.positive_uncovered_tail_retires_first hH he hu hpos
        obtain ⟨hold,hnew⟩ := Finset.mem_sdiff.mp hp
        refine ⟨p,Finset.mem_union_right _ hold,?_⟩
        intro hm
        rcases Finset.mem_union.mp hm with hl | hu
        · exact (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hold).2
        · exact hnew (hnext ▸ hu)
      · have hret : (T.latestTailChoices (H i) \ T.latestTailChoices (insert (u,v) (H i))).Nonempty := by
          rcases hmode with h | hv | ⟨w,hexit⟩
          · exact (hu h).elim
          · exact ⟨_,T.maximizing_covered_edge_retires_latest hH he hu hv hpos hmax⟩
          · by_cases hv : label T.chains v = none
            · exact ⟨_,T.maximizing_sole_exit_retires_latest hH he hu hv hexit hpos hmax⟩
            · exact ⟨_,T.maximizing_covered_edge_retires_latest hH he hu hv hpos hmax⟩
        obtain ⟨p,hp⟩ := hret
        obtain ⟨hold,hnew⟩ := Finset.mem_sdiff.mp hp
        refine ⟨p,Finset.mem_union_left _ hold,?_⟩
        intro hm
        rcases Finset.mem_union.mp hm with hl | hd
        · exact hnew (hnext ▸ hl)
        · exact (Finset.mem_filter.mp hold).2.1 (Finset.mem_filter.mp hd).2
    exact ⟨p,Finset.mem_sdiff.mpr ⟨ho,hn⟩⟩
  have ht := nonempty_deletion_budget F hanti r B hB hspent
  rw [hcount,hcount] at ht
  omega

/-- On a completely covered input, the comparison count at the start
of any phase bounds the actual remaining rounds to an admissible target. -/
theorem run_stopped_by_latest_count_fully_covered (D Q start : ℕ)
    (hD : 2 ≤ D) (hQ : D ≤ Q) (hall : ∀ v, label T.chains v ≠ none) :
    let A := T.algorithm D hD
    let K := (T.latestTailChoices (A.run start).1).card
    T.stopped Q (A.run (start+K)).1 := by
  let A := T.algorithm D hD
  let K := (T.latestTailChoices (A.run start).1).card
  let H := fun i => (A.run (start+i)).1
  change T.stopped Q (H K)
  have hnext (i : ℕ) : H (i+1) = (A.step (A.run (start+i))).1 := by
    simp only [H,Nat.add_succ,FiniteThresholdGreedy.System.run_succ]
  have hm : Monotone H := monotone_nat_of_le_succ (fun i => by
    rw [hnext]
    exact A.subset_step _)
  by_contra hbad
  have hcount := T.maximizing_covered_steps_latest_budget H hm (K+1)
    (Finset.range (K+1)) Finset.Subset.rfl (by
      intro i hi
      have hi' : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      let X := A.run (start+i)
      have ha : ¬ A.stopped X.1 := by
        intro hs
        apply hbad
        apply T.stopped_mono _ (hm hi')
        exact fun st hst => (hs st hst).trans hQ
      let e := A.bestEdge X ha
      have hstep : H (i+1) = insert e.1 (H i) := by
        rw [hnext]
        simp only [H,FiniteThresholdGreedy.System.step,dite_eq_left ha,X,e]
      refine ⟨X.2,e.1.1,e.1.2,e.2.1,hstep,?_,?_,hall _,Or.inl (hall _)⟩
      · rw [hnext]
        exact A.step_potential_lt X ha
      · rw [hstep]
        exact e.2.2)
  rw [Finset.card_range] at hcount
  change K+1+(T.latestTailChoices (H (K+1))).card ≤ K at hcount
  omega

end GreedyShortcuts.ChainDistance.Context
