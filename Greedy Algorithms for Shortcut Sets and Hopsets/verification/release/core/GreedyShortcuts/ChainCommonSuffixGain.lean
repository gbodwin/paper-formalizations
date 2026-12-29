import GreedyShortcuts.ChainFixedRootSuffix
import GreedyShortcuts.ChainWindowPositions
import GreedyShortcuts.ChainMarginalLocality
import GreedyShortcuts.ChainRectangleCharging

/-! A single insertion can pay for the increase in rebased distance
along a shared root-valid suffix. Prefixes are minimized separately
for their actual sources. -/

namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- Follow a legal chord to an important entry, then an allowed suffix.
The labels of the chord are already counted by the two pieces. -/
theorem insert_entry_suffix_distance_le {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u a b v : V} (he : (a,b) ∈ candidates T.G) (hua : Reachable T.G u a)
    (hub : (u,b) ∈ T.important) (r : DWalk b v) (hr : Allowed (T.graph H u) r) :
    T.distance (insert (a,b) H) u v ≤ T.distance H u a + T.count r := by
  let J := insert (a,b) H
  obtain ⟨p,hp,hpm⟩ := T.distance_spec H hua
  let dart : DWalk a b := .cons (by simpa using ((mem_candidates T.G _).mp he).1) .nil
  have hdart : Allowed (T.graph J u) dart := by
    change Allowed (T.graph J u) (Walk.cons _ Walk.nil)
    rw [allowed_cons]
    exact ⟨⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
      Or.inr (Or.inr (T.important_spec hub).2)⟩,allowed_nil _ _⟩
  have hmono := T.graph_mono (Finset.subset_insert (a,b) H) u
  have hall := (allowed_append _ _ _).mpr
    ⟨(allowed_append _ _ _).mpr ⟨allowed_mono hmono hp,hdart⟩,allowed_mono hmono hr⟩
  have hreach := reachable_trans (T.important_spec hub).1
    (T.reachable_from_walk_start hH r hr r.end_mem_support)
  apply (T.distance_le_walk J hreach ((p.append dart).append r) hall).trans
  rw [← hpm]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro c hc
  rw [T.chainSet_append,T.chainSet_append] at hc
  rcases Finset.mem_union.mp hc with hc | hc
  · rcases Finset.mem_union.mp hc with hc | hc
    · exact Finset.mem_union_left _ hc
    · obtain ⟨w,hw,hcolor⟩ := (T.mem_chainSet dart c).mp hc
      change w ∈ [a,b] at hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with hwa | hwb
      · subst w
        exact Finset.mem_union_left _ ((T.mem_chainSet p c).mpr ⟨a,p.end_mem_support,hcolor⟩)
      · subst w
        exact Finset.mem_union_right _ ((T.mem_chainSet r c).mpr ⟨b,r.start_mem_support,hcolor⟩)
  · exact Finset.mem_union_right _ hc

/-- Compare the old cost of the terminal with any earlier entry in the
same root-valid suffix. The old prefix is minimized for the actual source. -/
theorem fixed_suffix_distance_le {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u b t : V} (hsu : Reachable T.G s u) (hub : Reachable T.G u b)
    (r : DWalk b t) (hr : Allowed (T.graph H s) r) {c : I}
    (hcovered : label T.chains b = some c) :
    T.distance H u t + 1 ≤ T.distance H u b + T.count r := by
  obtain ⟨p,hp,hm⟩ := T.distance_spec H hub
  have hnew := T.fixed_root_tail_owner_admission hH hsu hub r hr
  have hreach := reachable_trans hub (T.reachable_from_walk_start hH r hr r.end_mem_support)
  have hd := T.distance_le_walk H hreach (p.append r)
    ((allowed_append _ p r).mpr ⟨hp,hnew⟩)
  have hc := T.count_append_covered p r hcovered
  omega

/-- Each pair in a rectangle may pay its own gain. -/
theorem rectangle_drop_lower_bound_weighted (H : Finset (V × V)) (e : V × V)
    (sources targets : Finset V) (saving : V → V → ℕ)
    (hpairs : ∀ u ∈ sources, ∀ v ∈ targets, (u,v) ∈ T.important)
    (hsave : ∀ u ∈ sources, ∀ v ∈ targets,
      saving u v ≤ T.distance H u v - T.distance (insert e H) u v) :
    (∑ u ∈ sources, ∑ v ∈ targets, saving u v) ≤
      T.potential H - T.potential (insert e H) := by
  classical
  rw [T.potential_drop_sum]
  have hsub : sources ×ˢ targets ⊆ T.important := by
    intro st hst
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hst
    exact hpairs _ hu _ hv
  calc
    _ = ∑ st ∈ sources ×ˢ targets, saving st.1 st.2 :=
      (Finset.sum_product sources targets (fun st => saving st.1 st.2)).symm
    _ ≤ ∑ st ∈ sources ×ˢ targets,
        (T.distance H st.1 st.2 - T.distance (insert e H) st.1 st.2) := by
      apply Finset.sum_le_sum
      intro st hst
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hst
      exact hsave _ hu _ hv
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Suffixes may branch after the new head. Their routes need only be
allowed by the common root, and their costs may vary by target. -/
theorem common_entry_fanout_gain {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a b : V} (he : (a,b) ∈ candidates T.G) (hb : (s,b) ∈ T.important)
    (sources targets : Finset V) (budget : V → ℕ)
    (hsrc : ∀ u ∈ sources, Reachable T.G s u ∧ Reachable T.G u a)
    (htargets : ∀ t ∈ targets, (s,t) ∈ T.important ∧
      ∃ q : DWalk b t, Allowed (T.graph H s) q ∧ T.count q ≤ budget t) :
    (∑ u ∈ sources, ∑ t ∈ targets, (T.distance H u t - T.distance H u a - budget t)) ≤
      T.potential H - T.potential (insert (a,b) H) := by
  have each (u : V) (hu : u ∈ sources) (t : V) (ht : t ∈ targets) :
      (u,t) ∈ T.important ∧
      T.distance H u t - T.distance H u a - budget t ≤
        T.distance H u t - T.distance (insert (a,b) H) u t := by
    obtain ⟨hsu,hua⟩ := hsrc u hu
    obtain ⟨hst,q,hq,hbudget⟩ := htargets t ht
    have hub := reachable_trans hua ((mem_candidates T.G _).mp he).2
    have hut := reachable_trans hub (T.reachable_from_walk_start hH q hq q.end_mem_support)
    have hnew := T.insert_entry_suffix_distance_le hH he hua (T.important_inherits hb hsu hub) q
      (T.fixed_root_tail_owner_admission hH hsu hub q hq)
    exact ⟨T.important_inherits hst hsu hut,by omega⟩
  exact T.rectangle_drop_lower_bound_weighted H (a,b) sources targets _
    (fun u hu t ht => (each u hu t ht).1) (fun u hu t ht => (each u hu t ht).2)

/-- The new cost of a retained entry in the common suffix. The tail
may be uncovered or off the root path. -/
theorem shared_suffix_route_at_positions {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u a t : V} (p : DWalk s t) (hp : Allowed (T.graph H s) p)
    {i j : ℕ} (hij : i ≤ j) (he : (a,p.getVert i) ∈ candidates T.G)
    (hi : (s,p.getVert i) ∈ T.important) (hj : (s,p.getVert j) ∈ T.important)
    (hsu : Reachable T.G s u) (hua : Reachable T.G u a) :
    (u,p.getVert j) ∈ T.important ∧
    T.distance (insert (a,p.getVert i) H) u (p.getVert j) ≤
      T.distance H u a + (T.count (p.take j) + 1 - T.count (p.take i)) := by
  have hui := reachable_trans hua ((mem_candidates T.G _).mp he).2
  let seg := segment p i j hij
  have hs : Allowed (T.graph H s) seg := allowed_subwalk hp (segment_isSubwalk p i j hij)
  have huv := reachable_trans hui (T.reachable_from_walk_start hH seg hs seg.end_mem_support)
  have hui' := T.important_inherits hi hsu hui
  have huv' := T.important_inherits hj hsu huv
  have hnew := T.insert_entry_suffix_distance_le hH he hua hui' seg
    (T.fixed_root_tail_owner_admission hH hsu hui seg hs)
  obtain ⟨ci,hci⟩ := T.important_covered hi
  have hseg := T.count_segment_exact hH p hp hij (by simp [hci])
  change T.count seg + T.count (p.take i) = T.count (p.take j) + 1 at hseg
  exact ⟨huv',by omega⟩

/-- Lower the cost at each retained entry using the actual old cost
of that entry, with no common lower bound on the terminal row costs. -/
theorem shared_suffix_gain_for_entries {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a t : V} (p : DWalk s t) (hp : Allowed (T.graph H s) p)
    (i : ℕ) (he : (a,p.getVert i) ∈ candidates T.G) (hi : (s,p.getVert i) ∈ T.important)
    (indices : Finset ℕ) (hinj : Set.InjOn p.getVert (indices : Set ℕ))
    (hentries : ∀ j ∈ indices, i ≤ j ∧ (s,p.getVert j) ∈ T.important)
    (sources : Finset V) (hsrc : ∀ u ∈ sources, Reachable T.G s u ∧ Reachable T.G u a) :
    (∑ u ∈ sources, ∑ j ∈ indices, (T.distance H u (p.getVert j) - T.distance H u a -
      (T.count (p.take j) + 1 - T.count (p.take i)))) ≤
        T.potential H - T.potential (insert (a,p.getVert i) H) := by
  classical
  let f : V × ℕ → V × V := fun st => (st.1,p.getVert st.2)
  let demands := sources ×ˢ indices
  let actual := demands.image f
  let J := insert (a,p.getVert i) H
  let saving := fun st : V × V => T.distance H st.1 st.2 - T.distance J st.1 st.2
  let claimed := fun st : V × ℕ => T.distance H st.1 (p.getVert st.2) - T.distance H st.1 a -
    (T.count (p.take st.2) + 1 - T.count (p.take i))
  have hf : Set.InjOn f (demands : Set (V × ℕ)) := by
    intro x hx y hy h
    have hxi := (Finset.mem_product.mp hx).2
    have hyi := (Finset.mem_product.mp hy).2
    exact Prod.ext (congrArg (fun st : V × V => st.1) h)
      (hinj hxi hyi (congrArg (fun st : V × V => st.2) h))
  have hactual : actual ⊆ T.important := by
    intro st hst
    obtain ⟨⟨u,j⟩,huj,rfl⟩ := Finset.mem_image.mp hst
    obtain ⟨hu,hj⟩ := Finset.mem_product.mp huj
    exact (T.shared_suffix_route_at_positions hH p hp (hentries j hj).1 he hi
      (hentries j hj).2 (hsrc u hu).1 (hsrc u hu).2).1
  rw [T.potential_drop_sum]
  change (∑ u ∈ sources, ∑ j ∈ indices, claimed (u,j)) ≤ ∑ st ∈ T.important, saving st
  calc
    _ = ∑ st ∈ demands, claimed st := (Finset.sum_product sources indices claimed).symm
    _ ≤ ∑ st ∈ demands, saving (f st) := by
      apply Finset.sum_le_sum
      rintro ⟨u,j⟩ huj
      obtain ⟨hu,hj⟩ := Finset.mem_product.mp huj
      have h := (T.shared_suffix_route_at_positions hH p hp (hentries j hj).1 he hi
        (hentries j hj).2 (hsrc u hu).1 (hsrc u hu).2).2
      change claimed (u,j) ≤ T.distance H u (p.getVert j) - T.distance J u (p.getVert j)
      dsimp only [claimed,J]
      omega
    _ = ∑ st ∈ actual, saving st := by
      symm
      exact Finset.sum_image (fun x hx y hy hxy => hf hx hy hxy)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hactual (fun _ _ _ => Nat.zero_le _)

/-- Every retained entry also supports a single row-specific saving
based on the final terminal cost. -/
theorem shared_suffix_margin_at_positions {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u a t : V} (p : DWalk s t) (hp : Allowed (T.graph H s) p)
    {i j : ℕ} (hij : i ≤ j) (he : (a,p.getVert i) ∈ candidates T.G)
    (hi : (s,p.getVert i) ∈ T.important) (hj : (s,p.getVert j) ∈ T.important)
    (hsu : Reachable T.G s u) (hua : Reachable T.G u a) :
    (u,p.getVert j) ∈ T.important ∧
    T.distance H u t - T.distance H u a - (T.count p + 1 - T.count (p.take i)) ≤
      T.distance H u (p.getVert j) - T.distance (insert (a,p.getVert i) H) u (p.getVert j) := by
  obtain ⟨huv,hnew⟩ := T.shared_suffix_route_at_positions hH p hp hij he hi hj hsu hua
  obtain ⟨cj,hcj⟩ := T.important_covered hj
  have hold := T.fixed_suffix_distance_le hH hsu (T.important_spec huv).1 (p.drop j)
    (allowed_subwalk hp (p.isSubwalk_drop j)) hcj
  have hsuf := T.count_append_exact hH (p.take j) (p.drop j)
    (by simpa only [Walk.append_take_drop_eq] using hp)
  rw [Walk.append_take_drop_eq,hcj,Option.toFinset_some,Finset.card_singleton] at hsuf
  have hmon := T.count_subwalk (p.isSubwalk_take i)
  have hij' := T.count_take_mono p hij
  exact ⟨huv,by omega⟩

/-- A product of distinct important pairs may pay a different lower bound
in each source row. -/
theorem rectangle_drop_lower_bound_by_source (H : Finset (V × V)) (e : V × V)
    (sources targets : Finset V) (saving : V → ℕ)
    (hpairs : ∀ u ∈ sources, ∀ v ∈ targets, (u,v) ∈ T.important)
    (hsave : ∀ u ∈ sources, ∀ v ∈ targets,
      saving u ≤ T.distance H u v - T.distance (insert e H) u v) :
    targets.card * (∑ u ∈ sources, saving u) ≤ T.potential H - T.potential (insert e H) := by
  have h := T.rectangle_drop_lower_bound_weighted H e sources targets (fun u _ => saving u)
    hpairs hsave
  simpa [Finset.sum_const,← Finset.mul_sum] using h

/-- A common chord pays the terminal distance gap across the last k
important entries. The sources need only reach the same tail and inherit
the entries from the same original ancestor. -/
theorem shared_suffix_margin {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s a t : V} (p : DWalk s t) (hp : Allowed (T.graph H s) p)
    (hmin : T.count p = T.distance H s t)
    (i : ℕ) (ha : Reachable T.G a (p.getVert i))
    (k : ℕ) (hk : 0 < k) (hroom : T.count (p.take i) + k ≤ T.count p)
    (sources : Finset V) (hsrc : ∀ u ∈ sources, Reachable T.G s u ∧ Reachable T.G u a) :
    ∃ b, (a,b) ∈ candidates T.G ∧
      k * (∑ u ∈ sources, (T.distance H u t - T.distance H u a - k)) ≤
        T.potential H - T.potential (insert (a,b) H) := by
  classical
  let M := T.count p
  have hlevels (j : Fin k) :
      ∃ pos, pos ≤ p.length ∧ T.count (p.take pos) = M-k+j.val+1 ∧
        (s,p.getVert pos) ∈ T.important := by
    have hlt := j.isLt
    exact T.exists_entry_level hH p hp _ (by omega) (by dsimp only [M] at *; omega)
  choose f hf using hlevels
  have hfcount (j : Fin k) : T.count (p.take (f j)) = M-k+j.val+1 := (hf j).2.1
  let first : Fin k := ⟨0,hk⟩
  let b := p.getVert (f first)
  have hpos : i ≤ f first := by
    by_contra hn
    have hm := T.count_take_mono p (show f first ≤ i by omega)
    rw [hfcount] at hm
    dsimp only [first,M] at hm
    omega
  have hib : Reachable T.G (p.getVert i) b :=
    (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      (reachable_segment (allowed_mono (fun _ _ h => h.1) hp) hpos)
  have hne : a ≠ b := by
    intro he
    have hab : a = p.getVert i := (acyclic_iff_reachable_antisymm T.G).mp T.acyclic
      _ _ ha (he ▸ hib)
    have hsame : p.getVert i = p.getVert (f first) := hab.symm.trans he
    exact (T.minimum_levels_distinct hH p hp hmin (by
      rw [hfcount]
      dsimp only [first,M]
      omega)) hsame
  have he : (a,b) ∈ candidates T.G :=
    (mem_candidates T.G _).mpr ⟨hne,reachable_trans ha hib⟩
  let vertex : Fin k → V := fun j => p.getVert (f j)
  have hinj : Function.Injective vertex := by
    intro j l heq
    have hj := T.minimum_take hH p hp hmin (f j)
    have hl := T.minimum_take hH p hp hmin (f l)
    have hsame := congrArg (T.distance H s) heq
    rw [hfcount] at hj hl
    change T.distance H s (p.getVert (f j)) = T.distance H s (p.getVert (f l)) at hsame
    exact Fin.ext (by omega)
  let targets := Finset.univ.image vertex
  have hcard : targets.card = k := by
    simp only [targets,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  have each (u : V) (hu : u ∈ sources) (j : Fin k) :
      (u,vertex j) ∈ T.important ∧
      T.distance H u t - T.distance H u a - k ≤
        T.distance H u (vertex j) - T.distance (insert (a,b) H) u (vertex j) := by
    have hij : f first ≤ f j := by
      by_cases h : first = j
      · simp only [h,le_refl]
      · by_contra hn
        have hm := T.count_take_mono p (show f j ≤ f first by omega)
        rw [hfcount,hfcount] at hm
        exact h (Fin.ext (by dsimp only [first] at *; omega))
    obtain ⟨hh,hs⟩ := hsrc u hu
    have hgap := T.shared_suffix_margin_at_positions hH p hp hij he (hf first).2.2
      (hf j).2.2 hh hs
    have hk' : T.count p + 1 - T.count (p.take (f first)) = k := by
      rw [hfcount]
      dsimp only [first,M]
      omega
    rw [hk'] at hgap
    exact hgap
  have hdrop := T.rectangle_drop_lower_bound_by_source H (a,b) sources targets
    (fun u => T.distance H u t - T.distance H u a - k)
    (by intro u hu v hv
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
        exact (each u hu j).1)
    (by intro u hu v hv
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
        exact (each u hu j).2)
  exact ⟨b,he,by simpa only [hcard] using hdrop⟩

end GreedyShortcuts.ChainDistance.Context
