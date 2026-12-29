import GreedyShortcuts.ChainSaturationClosure
import GreedyShortcuts.ChainUncoveredDomination

/-! Strict domination when a tail can move along an old path of zero
additional normalized cost, including an all-uncovered path. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths ChainFirst CanonicalSegments ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- A saturated path between equal labels can be taken under every
source's filter. For a covered label the base provides an internal route. -/
theorem same_label_route_all_sources {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u z : V} (huz : Reachable T.G u z) (hlabel : label T.chains u = label T.chains z)
    (hsat : T.distance H u z = T.endpointFloor u z) :
    ∃ q : DWalk u z, T.chainSet q = (label T.chains u).toFinset ∧
      ∀ s, Allowed (T.graph H s) q := by
  cases hu : label T.chains u with
  | none =>
    have hz := hlabel.symm.trans hu
    obtain ⟨q,hq,hcount⟩ := T.distance_spec H huz
    refine ⟨q,?_,T.uncovered_saturated_route_transfer hH hz q hq (hcount.trans hsat)⟩
    rw [T.chainSet_eq_endpoints_of_saturated q (hcount.trans hsat),hu,hz]
    simp
  | some c =>
    have hz := hlabel.symm.trans hu
    obtain ⟨q,hq,hallowed⟩ := T.internal_route_all_sources H huz hu hz
    exact ⟨q,by simpa using hq,hallowed⟩

/-- Shifting a tail along an old saturated same-label path, with the same
head still reachable, can only improve normalized distances. -/
theorem later_tail_distance_le {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u z v : V} (he : (u,v) ∈ candidates T.G) (hz : (z,v) ∈ candidates T.G)
    (huz : Reachable T.G u z) (hlabel : label T.chains u = label T.chains z)
    (hsat : T.distance H u z = T.endpointFloor u z) (s t : V) :
    T.distance (insert (z,v) H) s t ≤ T.distance (insert (u,v) H) s t := by
  classical
  by_cases hd : T.distance (insert (u,v) H) s t<T.distance H s t
  · have hr : Reachable T.G s t := by
      by_contra hn
      simp [distance,hn] at hd
    obtain ⟨p,hp,hmin⟩ := T.distance_spec (insert (u,v) H) hr
    have hbad : ¬Allowed (T.graph H s) p := by
      intro h
      exact (Nat.not_lt_of_ge ((T.distance_le_walk H hr p h).trans_eq hmin)) hd
    obtain ⟨_,_,_,_,_,hedge,_⟩ := T.improved_walk_insertion_decomposition hH he p hp hbad
    let J := insert (z,v) H
    obtain ⟨q,hqset,hq⟩ := T.same_label_route_all_sources hH huz hlabel hsat
    have ha : (⊤ : SimpleGraph V).Adj z v := by simpa using ((mem_candidates T.G _).mp hz).1
    let dart : DWalk z v := .cons ha .nil
    have hDart : Allowed (T.graph J s) dart := by
      change Allowed (T.graph J s) (.cons ha .nil)
      apply (allowed_cons (T.graph J s) ha .nil).mpr
      refine ⟨⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),?_⟩,allowed_nil _ _⟩
      simpa only [hlabel] using hedge.2
    have hRoute : Allowed (T.graph J s) (q.append dart) :=
      (allowed_append _ q dart).mpr ⟨allowed_mono (T.graph_mono (Finset.subset_insert _ _) s) (hq s),hDart⟩
    have hlabels : T.chainSet (q.append dart) ⊆ (label T.chains u).toFinset∪(label T.chains v).toFinset := by
      rw [T.chainSet_append,hqset]
      apply Finset.union_subset
      · exact Finset.subset_union_left
      · intro i hi
        obtain ⟨w,hw,hwlabel⟩ := (T.mem_chainSet dart i).mp hi
        change w∈[z,v] at hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl
        · exact Finset.mem_union_left _ (by simpa [hlabel] using hwlabel)
        · exact Finset.mem_union_right _ (by simpa using hwlabel)
    have hgraph : insert (u,v) H⊆insert (u,v) J :=
      Finset.insert_subset_insert (u,v) (Finset.subset_insert _ _)
    obtain ⟨p',hp',hpSet⟩ := T.eliminate_label_redundant_edge J (q.append dart) hRoute hlabels p
      (allowed_mono (T.graph_mono hgraph s) hp)
    exact (T.distance_le_walk J hr p' hp').trans ((Finset.card_le_card hpSet).trans_eq hmin)
  · exact (T.distance_antitone s t (Finset.subset_insert _ _)).trans (Nat.le_of_not_gt hd)

/-- Saturation for a later tail transports back across an old saturated
same-label path, if the destination is important for the old tail. -/
theorem unsaturated_later_tail {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u z w : V} (huw : (u,w) ∈ T.unsaturated H) (huz : Reachable T.G u z)
    (hzw : Reachable T.G z w) (hlabel : label T.chains u = label T.chains z)
    (hsat : T.distance H u z = T.endpointFloor u z) : (z,w) ∈ T.unsaturated H := by
  have huwi := (Finset.mem_filter.mp huw).1
  have hzwi := T.important_inherits huwi huz hzw
  refine Finset.mem_filter.mpr ⟨hzwi,?_⟩
  change T.endpointFloor z w < T.distance H z w
  by_contra hn
  have hsat' : T.distance H z w = T.endpointFloor z w :=
    (Nat.le_of_not_gt hn).antisymm (T.endpointFloor_le_distance H hzw)
  obtain ⟨r,hr,hrc⟩ := T.distance_spec H hzw
  have hrs := T.saturated_route_transfer_legal hH huwi hzwi r hr (hrc.trans hsat')
  obtain ⟨q,hqset,hq⟩ := T.same_label_route_all_sources hH huz hlabel hsat
  have hd := T.distance_le_walk H (T.important_spec huwi).1 _
    ((allowed_append _ q r).mpr ⟨hq u,hrs⟩)
  have hs : T.chainSet (q.append r) = T.chainSet r := by
    rw [T.chainSet_append,hqset,Finset.union_eq_right]
    intro j hj
    exact (T.mem_chainSet r j).mpr ⟨z,r.start_mem_support,by simpa [hlabel] using hj⟩
  have hfloor : T.endpointFloor z w = T.endpointFloor u w := by simp [endpointFloor,hlabel]
  rw [show T.count (q.append r) = T.count r from congrArg Finset.card hs,hrc,hsat',hfloor] at hd
  exact (Nat.not_lt_of_ge hd) (Finset.mem_filter.mp huw).2

/-- Moving the tail of a new dart along an old saturated same-label path
moves its new saturation witnesses as well. -/
theorem later_tail_saturates {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u z v w : V} (he : (u,v) ∈ candidates T.G) (hzv : (z,v) ∈ candidates T.G)
    (huz : Reachable T.G u z) (hlabel : label T.chains u = label T.chains z)
    (hsat : T.distance H u z = T.endpointFloor u z) (huw : (u,w) ∈ T.unsaturated H)
    (hnew : T.distance (insert (u,v) H) u w = T.endpointFloor u w) :
    (z,w) ∈ T.unsaturated H ∧ T.distance (insert (z,v) H) z w = T.endpointFloor z w := by
  classical
  have huwi := (Finset.mem_filter.mp huw).1
  have huw' := (T.important_spec huwi).1
  obtain ⟨p,hp,hpc⟩ := T.distance_spec (insert (u,v) H) huw'
  have hbad : ¬ Allowed (T.graph H u) p := by
    intro hpold
    have hd := T.distance_le_walk H huw' p hpold
    rw [hpc,hnew] at hd
    exact (Nat.not_lt_of_ge hd) (Finset.mem_filter.mp huw).2
  obtain ⟨h,l,r,hform,_,heRule,hr⟩ := T.improved_walk_insertion_decomposition hH he p hp hbad
  have hvw : Reachable T.G v w :=
    (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      ⟨r,allowed_mono (fun _ _ e => e.1) hr⟩
  have hzw := reachable_trans ((mem_candidates T.G _).mp hzv).2 hvw
  refine ⟨T.unsaturated_later_tail hH huw huz hzw hlabel hsat,?_⟩
  let J := insert (z,v) H
  have hJ : J ⊆ candidates T.G := Finset.insert_subset hzv hH
  have ha : (⊤ : SimpleGraph V).Adj z v := by simpa using ((mem_candidates T.G _).mp hzv).1
  let q : DWalk z w := .cons ha r
  have hqu : Allowed (T.graph J u) q := by
    change Allowed (T.graph J u) (.cons ha r)
    apply (allowed_cons (T.graph J u) ha r).mpr
    refine ⟨⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),?_⟩,
      allowed_mono (T.graph_mono (Finset.subset_insert _ _) u) hr⟩
    simpa only [hlabel] using heRule.2
  have hqc : T.chainSet q ⊆ T.chainSet p := by
    intro i hi
    obtain ⟨x,hx,hxi⟩ := (T.mem_chainSet q i).mp hi
    change x ∈ z :: r.support at hx
    rcases List.mem_cons.mp hx with heq | hx
    · subst x
      exact (T.mem_chainSet p i).mpr ⟨u,p.start_mem_support,by simpa only [hlabel] using hxi⟩
    · rw [hform,T.chainSet_append]
      exact Finset.mem_union_right _ ((T.mem_chainSet (.cons h r) i).mpr
        ⟨x,by simpa only [Walk.support_cons] using List.mem_cons_of_mem u hx,hxi⟩)
  have hfloor : T.endpointFloor u w = T.endpointFloor z w := by simp [endpointFloor,hlabel]
  apply Nat.le_antisymm _ (T.endpointFloor_le_distance J hzw)
  exact (T.distance_le_walk J hzw q (T.allowed_rebase hJ huz q hqu)).trans
    ((Finset.card_le_card hqc).trans_eq (hpc.trans (hnew.trans hfloor)))

/-- A positive raw insertion is strictly dominated by a legal insertion
with the same head and a strictly later tail reachable at zero additional
normalized cost with the same label, including two uncovered tails. -/
theorem later_tail_strict {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u z v : V} (he : (u,v) ∈ candidates T.G) (hzv : (z,v) ∈ candidates T.G)
    (huz : Reachable T.G u z) (hne : u ≠ z) (hlabel : label T.chains u = label T.chains z)
    (hsat : T.distance H u z = T.endpointFloor u z)
    (hpos : T.potential (insert (u,v) H) < T.potential H) :
    T.potential (insert (z,v) H) < T.potential (insert (u,v) H) := by
  obtain ⟨w,huw,hnew⟩ := T.positive_choice_new_saturation hH he hpos
  obtain ⟨hzw,hsat'⟩ := T.later_tail_saturates hH he hzv huz hlabel hsat huw hnew
  have hzwi := (Finset.mem_filter.mp hzw).1
  have hzw' := (T.important_spec hzwi).1
  have hunreach : ¬ Reachable T.G z u := fun h => hne
    ((acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ huz h)
  have hold : T.distance (insert (u,v) H) z w = T.distance H z w := by
    apply (T.distance_antitone z w (Finset.subset_insert _ _)).antisymm
    by_contra hn
    obtain ⟨p,hp,hpc⟩ := T.distance_spec (insert (u,v) H) hzw'
    have hbad : ¬ Allowed (T.graph H z) p := by
      intro h
      exact hn ((T.distance_le_walk H hzw' p h).trans_eq hpc)
    obtain ⟨_,q,_,_,hq,_,_⟩ := T.improved_walk_insertion_decomposition hH he p hp hbad
    exact hunreach ((reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      ⟨q,allowed_mono (fun _ _ h => h.1) hq⟩)
  apply Finset.sum_lt_sum (fun st _ => T.later_tail_distance_le hH he hzv huz hlabel hsat st.1 st.2)
  exact ⟨(z,w),hzwi,by rw [hsat',hold]; exact (Finset.mem_filter.mp hzw).2⟩

/-- A positive maximizing choice cannot move its tail strictly forward
along a saturated same-label path and still have a legal edge to the head. -/
theorem max_choice_no_later_saturated_tail {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u v : V} (he : (u,v) ∈ candidates T.G)
    (hpos : T.potential (insert (u,v) H) < T.potential H)
    (hmax : ∀ f ∈ candidates T.G, T.potential (insert (u,v) H) ≤ T.potential (insert f H))
    {z : V} (hlabel : label T.chains u = label T.chains z) (huz : Reachable T.G u z)
    (hsat : T.distance H u z = T.endpointFloor u z) (hzv : (z,v) ∈ candidates T.G) : u = z := by
  by_contra hne
  exact (Nat.not_lt_of_ge (hmax (z,v) hzv)) (T.later_tail_strict hH he hzv huz hne hlabel hsat hpos)

/-- A forward path within one covered chain has the endpoint cost. -/
theorem same_chain_saturated (H : Finset (V × V)) {u z : V} (huz : Reachable T.G u z)
    {c : I} (hu : label T.chains u = some c) (hz : label T.chains z = some c) :
    T.distance H u z = T.endpointFloor u z := by
  obtain ⟨q,hqset,hq⟩ := T.internal_route_all_sources H huz hu hz
  have hcount : T.count q = T.endpointFloor u z := by simp [count,hqset,endpointFloor,hu,hz]
  exact ((T.distance_le_walk H huz q (hq u)).trans_eq hcount).antisymm
    (T.endpointFloor_le_distance H huz)

/-- Every positive raw maximizer at a covered tail lies at the last
possible vertex of its chain for that head, for every maximizing tie. -/
theorem max_choice_no_later_covered_tail {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u v : V} (he : (u,v) ∈ candidates T.G)
    (hpos : T.potential (insert (u,v) H) < T.potential H)
    (hmax : ∀ f ∈ candidates T.G, T.potential (insert (u,v) H) ≤ T.potential (insert f H))
    {c : I} (hu : label T.chains u = some c) {z : V}
    (hz : label T.chains z = some c) (huz : Reachable T.G u z)
    (hzv : (z,v) ∈ candidates T.G) : u = z := by
  exact T.max_choice_no_later_saturated_tail hH he hpos hmax (hu.trans hz.symm) huz
    (T.same_chain_saturated H huz hu hz) hzv

private theorem same_chain_reach_total {u z : V} {c : I}
    (hu : label T.chains u = some c) (hz : label T.chains z = some c) :
    Reachable T.G u z ∨ Reachable T.G z u := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (mem_of_label T.chains hu)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (mem_of_label T.chains hz)
  rcases lt_trichotomy i j with h | rfl | h
  · exact Or.inl ((T.chains c).forward _ _ h)
  · exact Or.inl (reachable_refl T.G _)
  · exact Or.inr ((T.chains c).forward _ _ h)

/-- A positive maximizing covered-to-covered insertion saturates the
entire set of important demands to that head from its tail chain. -/
theorem max_choice_saturates_whole_chain_entry {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {u v : V} (he : (u,v) ∈ candidates T.G)
    (hpos : T.potential (insert (u,v) H) < T.potential H)
    (hmax : ∀ f ∈ candidates T.G, T.potential (insert (u,v) H) ≤ T.potential (insert f H))
    (hv : label T.chains v ≠ none) {c : I} (hu : label T.chains u = some c) {s : V}
    (hs : label T.chains s = some c) (hsv : (s,v) ∈ T.important) :
    T.distance (insert (u,v) H) s v = T.endpointFloor s v := by
  let J := insert (u,v) H
  have hJ : J ⊆ candidates T.G := Finset.insert_subset he hH
  have himportant := (Finset.mem_filter.mp (T.positive_covered_choice hH he hv hpos)).1
  have hnew := T.direct_important_candidate_saturated H he himportant
  have hsv' := (T.important_spec hsv).1
  have hsne : s ≠ v := by
    intro heq
    subst s
    exact (Nat.ne_of_lt hpos) (T.potential_insert_internal_eq H ((mem_candidates T.G _).mp he).2 hu hs)
  have hsu : Reachable T.G s u := by
    rcases T.same_chain_reach_total hs hu with h | h
    · exact h
    · have heq := T.max_choice_no_later_covered_tail hH he hpos hmax hu hs h
        ((mem_candidates T.G _).mpr ⟨hsne,hsv'⟩)
      subst s
      exact reachable_refl T.G _
  apply Nat.le_antisymm _ (T.endpointFloor_le_distance J hsv')
  by_contra hn
  have hunsat : (s,v) ∈ T.unsaturated J := Finset.mem_filter.mpr ⟨hsv,Nat.lt_of_not_ge hn⟩
  have hlate := T.unsaturated_later_tail hJ hunsat hsu ((mem_candidates T.G _).mp he).2
    (hs.trans hu.symm) (T.same_chain_saturated J hsu hs hu)
  exact (Nat.ne_of_gt (Finset.mem_filter.mp hlate).2) hnew

/-- In the sole-exit case, a maximizing uncovered-head choice also fills
the important demands to that exit from its covered tail's chain. -/
theorem unique_retiringExit_saturates_whole_chain_entry {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {u y w : V} (he : (u,y) ∈ candidates T.G)
    (hy : label T.chains y = none) (hone : T.retiringExits H (u,y) = {(u,w)})
    (hpos : T.potential (insert (u,y) H) < T.potential H)
    (hmax : ∀ f ∈ candidates T.G, T.potential (insert (u,y) H) ≤ T.potential (insert f H))
    {c : I} (hu : label T.chains u = some c) {s : V} (hs : label T.chains s = some c)
    (hsw : (s,w) ∈ T.important) :
    T.distance (insert (u,y) H) s w = T.endpointFloor s w := by
  have hw : (u,w) ∈ T.retiringExits H (u,y) := hone ▸ Finset.mem_singleton_self _
  have hf := (Finset.mem_filter.mp hw).1
  have hsame := T.unique_retiringExit_maximizer hH he hy hone hmax
  have heq : T.potential (insert (u,w) H) = T.potential (insert (u,y) H) :=
    Finset.sum_congr rfl hsame
  exact (hsame (s,w) hsw).symm.trans (T.max_choice_saturates_whole_chain_entry hH hf
    (heq.trans_lt hpos) (fun f h => heq.trans_le (hmax f h))
    (T.retiringExit_has_covered_head hw) hu hs hsw)

end GreedyShortcuts.ChainDistance.Context
