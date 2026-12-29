import GreedyShortcuts.ChainInsertionFrontier
import GreedyShortcuts.ChainPrefixSavings

/-! A path using a candidate can only use other shortcuts that can
precede or follow it in the original reachability order. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths CanonicalSegments ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- Two darts can be traversed in this order on an original-closure path. -/
def edgePrecedes (e f : V × V) : Prop :=
  Reachable T.G e.2 f.1

/-- Keep the old state and the new edges that can share a path with the
candidate, in either order. -/
noncomputable def relevantAugmentation (H J : Finset (V × V)) (e : V × V) : Finset (V × V) := by
  classical
  exact H ∪ J.filter (fun f => T.edgePrecedes e f ∨ T.edgePrecedes f e)

theorem relevantAugmentation_subset {H J : Finset (V × V)}
    (hHJ : H ⊆ J) (e : V × V) : T.relevantAugmentation H J e ⊆ J := by
  classical
  exact Finset.union_subset hHJ (Finset.filter_subset _ _)

theorem reachable_from_walk_start {J : Finset (V × V)}
    (hJ : J ⊆ candidates T.G) {s u v : V}
    (p : DWalk u v) (hp : Allowed (T.graph J s) p) {q : V} (hq : q ∈ p.support) :
    Reachable T.G u q :=
  (reachable_augment_iff T.G _ (T.augmentation_legal hJ) _ _).mp
    ⟨p.takeUntil q hq,allowed_mono (fun _ _ h => h.1) (allowed_subwalk hp (p.isSubwalk_takeUntil hq))⟩

theorem reachable_to_walk_end {J : Finset (V × V)}
    (hJ : J ⊆ candidates T.G) {s u v : V}
    (p : DWalk u v) (hp : Allowed (T.graph J s) p) {q : V} (hq : q ∈ p.support) :
    Reachable T.G q v :=
  (reachable_augment_iff T.G _ (T.augmentation_legal hJ) _ _).mp
    ⟨p.dropUntil q hq,allowed_mono (fun _ _ h => h.1) (allowed_subwalk hp (p.isSubwalk_dropUntil hq))⟩

private theorem allowed_relevant {H J : Finset (V × V)} {e : V × V}
    {s u v : V} (p : DWalk u v) (hp : Allowed (T.graph J s) p)
    (hcomp : ∀ d ∈ p.darts, T.edgePrecedes e d.toProd ∨ T.edgePrecedes d.toProd e) :
    Allowed (T.graph (T.relevantAugmentation H J e) s) p := by
  classical
  intro d hd
  obtain ⟨hGraph,hentry⟩ := hp d hd
  refine ⟨?_,hentry⟩
  rcases hGraph with hG | hbase
  · exact Or.inl hG
  rcases Finset.mem_union.mp hbase with hbase | hJ
  · exact Or.inr (Finset.mem_union_left _ hbase)
  · exact Or.inr (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hJ,hcomp d hd⟩)))

/-- The new distance is the smaller of the old full distance and the
distance after inserting the candidate into its relevant substate. All
three distances use the same original source. -/
theorem distance_insert_eq_min_relevant {H J : Finset (V × V)}
    (hHJ : H ⊆ J) (hJ : J ⊆ candidates T.G) {e : V × V}
    (he : e ∈ candidates T.G) {s t : V} (hr : Reachable T.G s t) :
    T.distance (insert e J) s t =
      min (T.distance J s t) (T.distance (insert e (T.relevantAugmentation H J e)) s t) := by
  have hsub : T.relevantAugmentation H J e ⊆ J := T.relevantAugmentation_subset hHJ e
  apply le_antisymm
  · exact le_min (T.distance_antitone s t (Finset.subset_insert _ _))
      (T.distance_antitone s t (Finset.insert_subset_insert _ hsub))
  · by_cases hdrop : T.distance (insert e J) s t < T.distance J s t
    · obtain ⟨p,hp,hmin⟩ := T.distance_spec (insert e J) hr
      have hn : ¬ Allowed (T.graph J s) p :=
        fun h => (Nat.not_lt_of_ge ((T.distance_le_walk J hr p h).trans_eq hmin)) hdrop
      obtain ⟨x,y⟩ := e
      obtain ⟨a,l,r,heq,hl,hd,ht⟩ := T.improved_walk_insertion_decomposition hJ he p hp hn
      let E := T.relevantAugmentation H J (x,y)
      have hleft : Allowed (T.graph E s) l :=
        T.allowed_relevant l hl (fun d hd => Or.inr
          (T.reachable_to_walk_end hJ l hl (l.dart_snd_mem_support_of_mem_darts hd)))
      have hright : Allowed (T.graph E s) r :=
        T.allowed_relevant r ht (fun d hd => Or.inl
          (T.reachable_from_walk_start hJ r ht (r.dart_fst_mem_support_of_mem_darts hd)))
      have hall : Allowed (T.graph (insert (x,y) E) s) p := by
        rw [heq,allowed_append,allowed_cons]
        exact ⟨allowed_mono (T.graph_mono (Finset.subset_insert _ _) _) hleft,
          ⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),hd.2⟩,
          allowed_mono (T.graph_mono (Finset.subset_insert _ _) _) hright⟩
      exact (min_le_right _ _).trans ((T.distance_le_walk _ hr p hall).trans_eq hmin)
    · exact (min_le_left _ _).trans (Nat.le_of_not_gt hdrop)

/-- The marginal in the complete newer state is at most the candidate's
marginal after keeping just its relevant additions. -/
theorem marginal_le_relevant {H J : Finset (V × V)}
    (hHJ : H ⊆ J) (hJ : J ⊆ candidates T.G) {e : V × V} (he : e ∈ candidates T.G) :
    T.potential J - T.potential (insert e J) ≤
      T.potential (T.relevantAugmentation H J e) -
        T.potential (insert e (T.relevantAugmentation H J e)) := by
  rw [T.potential_drop_sum,T.potential_drop_sum]
  apply Finset.sum_le_sum
  intro st hi
  have heq := T.distance_insert_eq_min_relevant hHJ hJ he (T.important_spec hi).1
  have hle := T.distance_antitone st.1 st.2 (T.relevantAugmentation_subset hHJ e)
  change T.distance J st.1 st.2 ≤ T.distance (T.relevantAugmentation H J e) st.1 st.2 at hle
  rw [heq]
  omega

/-- A growing raw marginal requires at least one new edge that can
share a path with the candidate. -/
theorem marginal_growth_requires_comparable {H J : Finset (V × V)}
    (hHJ : H ⊆ J) (hJ : J ⊆ candidates T.G) {e : V × V} (he : e ∈ candidates T.G)
    (hgrow : T.potential H - T.potential (insert e H) <
      T.potential J - T.potential (insert e J)) :
    ∃ f ∈ J \ H, T.edgePrecedes e f ∨ T.edgePrecedes f e := by
  classical
  by_contra hn
  have hlocal : T.relevantAugmentation H J e = H := by
    apply Finset.union_eq_left.mpr
    intro f hf
    obtain ⟨hmem,hpre⟩ := Finset.mem_filter.mp hf
    by_contra hnot
    exact hn ⟨f,Finset.mem_sdiff.mpr ⟨hmem,hnot⟩,hpre⟩
  have h := T.marginal_le_relevant hHJ hJ he
  rw [hlocal] at h
  exact (not_lt_of_ge h) hgrow

end GreedyShortcuts.ChainDistance.Context
