import GreedyShortcuts.ChainNewSaturation
import GreedyShortcuts.ChainPrefixSavings

/-! The checked covered-head substitutes for an uncovered-head insertion
are exact, fresh saturation events in the insertion tail's row. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset DirectedPaths ChainFirst
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- Legal closure edges in the same tail row whose important demand is
newly saturated by the insertion. -/
noncomputable def retiringExits (H : Finset (V × V)) (e : V × V) : Finset (V × V) := by
  classical
  exact (candidates T.G).filter (fun f => f.1=e.1 ∧ f∈T.unsaturated H ∧
    T.distance (insert e H) f.1 f.2=T.endpointFloor f.1 f.2)

theorem retiringExits_subset (H : Finset (V × V)) (e : V × V) :
    T.retiringExits H e ⊆ T.unsaturated H \ T.unsaturated (insert e H) := by
  intro f hf
  obtain ⟨_,_,hbefore,hafter⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_sdiff.mpr ⟨hbefore,fun hf' => (Nat.ne_of_gt (Finset.mem_filter.mp hf').2) hafter⟩

theorem retiringExit_has_covered_head {H : Finset (V × V)} {e f : V × V}
    (hf : f∈T.retiringExits H e) : label T.chains f.2≠none := by
  obtain ⟨_,_,hu,_⟩ := Finset.mem_filter.mp hf
  obtain ⟨c,hc⟩ := T.important_covered (Finset.mem_filter.mp hu).1
  simp [hc]

/-- A newly retired exit has zero marginal in every later legal state. -/
theorem retiringExit_future_redundant {H J : Finset (V × V)} {e f : V × V}
    (hJ : J⊆candidates T.G) (hsub : insert e H⊆J) (hf : f∈T.retiringExits H e) :
    T.potential (insert f J)=T.potential J := by
  obtain ⟨_,_,hu,hs⟩ := Finset.mem_filter.mp hf
  exact T.saturated_edge_stays_redundant hJ hsub (Finset.mem_filter.mp hu).1 hs

theorem retiringExits_disjoint {H J : Finset (V × V)} {e f : V × V}
    (hsub : insert e H⊆J) : Disjoint (T.retiringExits H e) (T.retiringExits J f) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact (Finset.mem_sdiff.mp (T.retiringExits_subset H e ha)).2
    (T.unsaturated_antitone hsub (Finset.mem_sdiff.mp (T.retiringExits_subset J f hb)).1)

/-- Each actual improvement made by an uncovered-head insertion can be
replicated by one shortcut from the set of that insertion's retiring exits. -/
theorem retiringExit_of_improvement {H : Finset (V × V)} (hH : H⊆candidates T.G)
    {e st : V × V} (he : e∈candidates T.G) (hhead : label T.chains e.2=none) (hst : st∈T.important)
    (hdrop : T.distance (insert e H) st.1 st.2<T.distance H st.1 st.2) :
    ∃ f∈T.retiringExits H e,
      T.distance (insert f H) st.1 st.2≤T.distance (insert e H) st.1 st.2 := by
  obtain ⟨u,v⟩ := e
  obtain ⟨w,hlegal,hu,hs,hd⟩ := T.uncovered_improvement_domination_witness hH he hhead hst hdrop
  exact ⟨(u,w),Finset.mem_filter.mpr ⟨hlegal,rfl,hu,hs⟩,hd⟩

/-- Simultaneous insertion of the retiring exits dominates the original
uncovered-head insertion on all important demands. -/
theorem retiringExits_distances_le {H : Finset (V × V)} (hH : H⊆candidates T.G)
    {e st : V × V} (he : e∈candidates T.G) (hhead : label T.chains e.2=none) (hst : st∈T.important) :
    T.distance (H∪T.retiringExits H e) st.1 st.2≤T.distance (insert e H) st.1 st.2 := by
  by_cases hd : T.distance (insert e H) st.1 st.2<T.distance H st.1 st.2
  · obtain ⟨f,hf,hs⟩ := T.retiringExit_of_improvement hH he hhead hst hd
    have hsub : insert f H⊆H∪T.retiringExits H e :=
      Finset.insert_subset (Finset.mem_union_right _ hf) Finset.subset_union_left
    exact (T.distance_antitone st.1 st.2 hsub).trans hs
  · exact (T.distance_antitone st.1 st.2 Finset.subset_union_left).trans (Nat.le_of_not_gt hd)

theorem uncovered_drop_le_sum_retiringExits {H : Finset (V × V)} (hH : H⊆candidates T.G)
    {e : V × V} (he : e∈candidates T.G) (hhead : label T.chains e.2=none) :
    T.potential H-T.potential (insert e H) ≤
      ∑ f∈T.retiringExits H e,(T.potential H-T.potential (insert f H)) := by
  rw [T.potential_drop_sum]
  calc
    _ ≤ ∑ st∈T.important,∑ f∈T.retiringExits H e,
        (T.distance H st.1 st.2-T.distance (insert f H) st.1 st.2) := by
      apply Finset.sum_le_sum
      intro st hst
      by_cases hd : T.distance (insert e H) st.1 st.2<T.distance H st.1 st.2
      · obtain ⟨f,hf,hs⟩ := T.retiringExit_of_improvement hH he hhead hst hd
        exact (Nat.sub_le_sub_left hs _).trans (Finset.single_le_sum (f := fun f =>
          T.distance H st.1 st.2-T.distance (insert f H) st.1 st.2) (fun _ _ => Nat.zero_le _) hf)
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hd)]
        exact Nat.zero_le _
    _ = _ := by rw [Finset.sum_comm]; simp only [← T.potential_drop_sum]

/-- If there is exactly one retiring exit, replacing a maximizing
uncovered-head choice by it preserves every important distance in that
round. This conclusion is for the two immediate successor states. -/
theorem unique_retiringExit_maximizer {H : Finset (V × V)} (hH : H⊆candidates T.G)
    {e f : V × V} (he : e∈candidates T.G) (hhead : label T.chains e.2=none)
    (hone : T.retiringExits H e={f})
    (hbest : ∀ g∈candidates T.G, T.potential (insert e H)≤T.potential (insert g H)) :
    ∀ st∈T.important, T.distance (insert f H) st.1 st.2=T.distance (insert e H) st.1 st.2 := by
  classical
  have hf : f∈T.retiringExits H e := hone ▸ Finset.mem_singleton_self _
  have hlegal : f∈candidates T.G := (Finset.mem_filter.mp hf).1
  have hle (st : V × V) (hst : st∈T.important) :
      T.distance (insert f H) st.1 st.2≤T.distance (insert e H) st.1 st.2 := by
    have hh := T.retiringExits_distances_le hH he hhead hst
    rwa [hone,Finset.union_singleton] at hh
  intro st hst
  by_contra hn
  have hs : T.potential (insert f H)<T.potential (insert e H) :=
    Finset.sum_lt_sum hle ⟨st,hst,lt_of_le_of_ne (hle st hst) hn⟩
  exact (Nat.not_lt_of_ge (hbest f hlegal)) hs

end GreedyShortcuts.ChainDistance.Context
