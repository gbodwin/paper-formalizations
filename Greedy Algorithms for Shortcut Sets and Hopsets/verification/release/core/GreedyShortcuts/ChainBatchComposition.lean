import GreedyShortcuts.ChainMarginalLocality
import GreedyShortcuts.ChainCutBatch
import GreedyShortcuts.ChainGuard
import GreedyShortcuts.ChainInternalRedundancy

/-! Every improvement from a batch of useful darts is dominated by the
shortcut joining the first new tail to the last new head on that route. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem edgePrecedes_asymm {e f : V × V}
    (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G)
    (hef : T.edgePrecedes e f) : ¬ T.edgePrecedes f e := by
  intro hfe
  obtain ⟨hne,hre⟩ := (mem_candidates T.G e).mp he
  have hrf := (mem_candidates T.G f).mp hf |>.2
  exact hne ((acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hre
    (reachable_trans hef (reachable_trans hrf hfe)))

theorem composed_candidate_legal {e f : V × V}
    (he : e ∈ candidates T.G) (hf : f ∈ candidates T.G)
    (h : e = f ∨ T.edgePrecedes e f) : (e.1,f.2) ∈ candidates T.G := by
  cases h with
  | inl h => subst f; exact he
  | inr h =>
    obtain ⟨hne,hr⟩ := (mem_candidates T.G e).mp he
    have hf := (mem_candidates T.G f).mp hf |>.2
    have hforward := reachable_trans h hf
    apply (mem_candidates T.G _).mpr
    refine ⟨?_, reachable_trans hr hforward⟩
    intro heq
    rw [← heq] at hforward
    exact hne ((acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hr hforward)

/-- Positive-gain darts can be used as the last edge when compressing
a route. The insertion's head either has no label or enters a new chain. -/
def replacementHead (e : V × V) : Prop :=
  label T.chains e.2 = none ∨ label T.chains e.1 ≠ label T.chains e.2

theorem replacementHead_of_positive (H : Finset (V × V)) {e : V × V}
    (he : e ∈ candidates T.G) (hg : T.potential (insert e H) < T.potential H) :
    T.replacementHead e := by
  obtain ⟨u,v⟩ := e
  by_cases hv : label T.chains v = none
  · exact Or.inl hv
  · right
    intro heq
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hv
    have hs := T.potential_insert_internal_eq H ((mem_candidates T.G _).mp he).2
      (heq.trans hc) hc
    exact (Nat.ne_of_lt hg) hs

private theorem count_splice_le {s x y t : V}
    (l : DWalk s x) (r : DWalk y t) (h : (⊤ : SimpleGraph V).Adj x y) (p : DWalk s t)
    (hl : l.support ⊆ p.support) (hr : r.support ⊆ p.support) :
    T.count (l.append (.cons h r)) ≤ T.count p := by
  apply Finset.card_le_card
  intro c hc
  obtain ⟨v,hv,hcol⟩ := (T.mem_chainSet _ _).mp hc
  apply (T.mem_chainSet _ _).mpr
  refine ⟨v,?_,hcol⟩
  rcases (Walk.mem_support_append_iff _ _).mp hv with hv | hv
  · exact hl hv
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact hl l.end_mem_support
    · exact hr hv

/-- One candidate from the first and last actual new darts dominates
any strict batch improvement, in the unchanged original source filter. -/
theorem batch_improvement_has_composed_candidate {H Q : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hQ : Q ⊆ candidates T.G)
    (hhead : ∀ e ∈ Q, T.replacementHead e) {s t : V} (hr : Reachable T.G s t)
    (hdrop : T.distance (H ∪ Q) s t < T.distance H s t) :
    ∃ e ∈ Q, ∃ f ∈ Q, (e = f ∨ T.edgePrecedes e f) ∧
      T.distance (insert (e.1,f.2) H) s t ≤ T.distance (H ∪ Q) s t := by
  classical
  let J := H ∪ Q
  have hJ : J ⊆ candidates T.G := Finset.union_subset hH hQ
  obtain ⟨p,hp,hmin⟩ := T.distance_spec J hr
  have hn : ¬ Allowed (T.graph H s) p :=
    fun hpold => (Nat.not_lt_of_ge ((T.distance_le_walk H hr p hpold).trans_eq hmin)) hdrop
  obtain ⟨u,v,d,l,r,heq,hl,hd,hdn,hr'⟩ := first_disallowed_decomposition p hp hn
  have he := T.new_dart_mem_batch hd hdn
  by_cases hrold : Allowed (T.graph H s) r
  · refine ⟨(u,v),he,(u,v),he,Or.inl rfl,?_⟩
    have hh : Allowed (T.graph (insert (u,v) H) s) p := by
      rw [heq,allowed_append,allowed_cons]
      refine ⟨allowed_mono (T.graph_mono (Finset.subset_insert _ _) _) hl,
        ⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),hd.2⟩,
        allowed_mono (T.graph_mono (Finset.subset_insert _ _) _) hrold⟩
    exact (T.distance_le_walk _ hr p hh).trans_eq hmin
  · obtain ⟨x,y,hx,hf,hfn,r',hsub,hr'old⟩ := last_disallowed_edge_with_tail r hr' hrold
    have hfQ := T.new_dart_mem_batch hf hfn
    have hov : T.edgePrecedes (u,v) (x,y) := T.reachable_from_walk_start hJ r hr' hx
    have hnew := T.composed_candidate_legal (hQ he) (hQ hfQ) (Or.inr hov)
    have hadj : (⊤ : SimpleGraph V).Adj u y := by simpa using ((mem_candidates T.G _).mp hnew).1
    have hvalid : label T.chains u = label T.chains y ∨
        label T.chains y = none ∨ first T.chains s y = y := by
      rcases hhead (x,y) hfQ with hnone | hdiff
      · exact Or.inr (Or.inl hnone)
      · exact Or.inr (hf.2.resolve_left hdiff)
    have hpath : Allowed (T.graph (insert (u,y) H) s) (l.append (.cons hadj r')) := by
      rw [allowed_append,allowed_cons]
      exact ⟨allowed_mono (T.graph_mono (Finset.subset_insert _ _) _) hl,
        ⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),hvalid⟩,
        allowed_mono (T.graph_mono (Finset.subset_insert _ _) _) hr'old⟩
    have hlsub : l.support ⊆ p.support := by
      intro z hz
      rw [heq,Walk.mem_support_append_iff]
      exact Or.inl hz
    have hrsub : r'.support ⊆ p.support := by
      intro z hz
      rw [heq,Walk.mem_support_append_iff]
      exact Or.inr (List.mem_cons_of_mem _ ((Walk.isSubwalk_iff_support_isInfix.mp hsub).subset hz))
    exact ⟨(u,v),he,(x,y),hfQ,Or.inr hov,
      (T.distance_le_walk _ hr _ hpath).trans ((T.count_splice_le l r' hadj p hlsub hrsub).trans_eq hmin)⟩

/-- Distinct endpoint chords suffice. An incomparable batch has only
its individual candidates in this set. -/
noncomputable def batchCompositions (Q : Finset (V × V)) : Finset (V × V) := by
  classical
  exact ((Q ×ˢ Q).filter (fun p => p.1 = p.2 ∨ T.edgePrecedes p.1 p.2)).image
    (fun p => (p.1.1,p.2.2))

theorem batchCompositions_card_le (Q : Finset (V × V)) :
    (T.batchCompositions Q).card ≤ Q.card ^ 2 := by
  classical
  unfold batchCompositions
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp [pow_two])

theorem batchCompositions_legal {Q : Finset (V × V)} (hQ : Q ⊆ candidates T.G) :
    T.batchCompositions Q ⊆ candidates T.G := by
  classical
  intro e he
  obtain ⟨⟨f,g⟩,hfg,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hpair,hord⟩ := Finset.mem_filter.mp hfg
  obtain ⟨hf,hg⟩ := Finset.mem_product.mp hpair
  exact T.composed_candidate_legal (hQ hf) (hQ hg) hord

/-- The raw gain of the batch is bounded by the sum of the old gains
of all its distinct composed endpoint candidates. -/
theorem batch_drop_le_composition_sum {H Q : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hQ : Q ⊆ candidates T.G)
    (hhead : ∀ e ∈ Q, T.replacementHead e) :
    T.potential H - T.potential (H ∪ Q) ≤
      ∑ e ∈ T.batchCompositions Q,(T.potential H - T.potential (insert e H)) := by
  classical
  have hsum : T.potential H - T.potential (H ∪ Q) =
      ∑ st ∈ T.important,(T.distance H st.1 st.2 - T.distance (H ∪ Q) st.1 st.2) :=
    (Finset.sum_tsub_distrib _ (fun st _ => T.distance_antitone st.1 st.2
      Finset.subset_union_left)).symm
  rw [hsum]
  calc
    _ ≤ ∑ st ∈ T.important, ∑ e ∈ T.batchCompositions Q,
        (T.distance H st.1 st.2 - T.distance (insert e H) st.1 st.2) := by
      apply Finset.sum_le_sum
      intro st hi
      by_cases hd : T.distance (H ∪ Q) st.1 st.2 < T.distance H st.1 st.2
      · obtain ⟨e,he,f,hf,hord,hdist⟩ := T.batch_improvement_has_composed_candidate hH hQ hhead
          (T.important_spec hi).1 hd
        have hm : (e.1,f.2) ∈ T.batchCompositions Q :=
          Finset.mem_image.mpr ⟨(e,f),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he,hf⟩,hord⟩,rfl⟩
        exact (Nat.sub_le_sub_left hdist _).trans (Finset.single_le_sum (f :=
          fun g => T.distance H st.1 st.2 - T.distance (insert g H) st.1 st.2)
          (fun _ _ => Nat.zero_le _) hm)
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hd)]
        exact Nat.zero_le _
    _ = _ := by rw [Finset.sum_comm]; simp only [← T.potential_drop_sum]

end GreedyShortcuts.ChainDistance.Context
