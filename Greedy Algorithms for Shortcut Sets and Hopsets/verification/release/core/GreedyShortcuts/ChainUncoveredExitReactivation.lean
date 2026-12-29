import GreedyShortcuts.ChainUncoveredDomination

/-! Positive uncovered-head choices and their reactivation are determined
by literal first exits from uncovered vertices.
The retiring exits give exact substitution while the uncovered-tail arcs are fixed. -/

namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph ChainFirst DirectedPaths ShortcutWalk CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- The only arcs that can reach a first covered vertex from outside
the cover, with the final arc allowed to end at a covered vertex. -/
def uncoveredTailArc (H : Finset (V × V)) (x y : V) : Prop :=
  label T.chains x = none ∧ augment T.G (T.base ∪ H) x y

private theorem uncoveredTailArc_chainSet (H : Finset (V × V)) {a b : V}
    (p : DWalk a b) (hp : Allowed (T.uncoveredTailArc H) p) :
    T.chainSet p = (label T.chains b).toFinset := by
  induction p with
  | nil => ext i; simp [T.mem_chainSet]
  | @cons a b t h p ih =>
    obtain ⟨hd,hr⟩ := (allowed_cons (T.uncoveredTailArc H) h p).mp hp
    rw [← ih hr]
    ext i
    simp [T.mem_chainSet,hd.1]

private theorem uncoveredTailArc_allowed (H : Finset (V × V)) {s a b : V}
    (p : DWalk a b) (hp : Allowed (T.uncoveredTailArc H) p) (hb : first T.chains s b = b) :
    Allowed (T.graph H s) p := by
  induction p with
  | nil => exact allowed_nil _ _
  | @cons a b t h p ih =>
    obtain ⟨hd,hr⟩ := (allowed_cons (T.uncoveredTailArc H) h p).mp hp
    apply (allowed_cons (T.graph H s) h p).mpr
    refine ⟨⟨hd.2,?_⟩,ih hr hb⟩
    cases p with
    | nil => exact Or.inr (Or.inr hb)
    | @cons b c t h' p' =>
      exact Or.inr (Or.inl ((allowed_cons (T.uncoveredTailArc H) h' p').mp hr).1.1)

private theorem exists_first_covered_uncoveredTailArc {H : Finset (V × V)} {s a t : V}
    (p : DWalk a t) (hp : Allowed (T.graph H s) p)
    (ha : label T.chains a = none) (ht : label T.chains t ≠ none) :
    ∃ w, w ∈ p.support ∧ label T.chains w ≠ none ∧ first T.chains s w = w ∧
      Reachable (T.uncoveredTailArc H) a w := by
  induction p with
  | nil => exact (ht ha).elim
  | @cons a b t h p ih =>
    obtain ⟨hd,hr⟩ := (allowed_cons (T.graph H s) h p).mp hp
    have harc : T.uncoveredTailArc H a b := ⟨ha,hd.1⟩
    by_cases hb : label T.chains b = none
    · obtain ⟨w,hw,hwc,hwf,hwr⟩ := ih hr hb ht
      exact ⟨w,List.mem_cons_of_mem a hw,hwc,hwf,reachable_trans (reachable_edge harc) hwr⟩
    · have hab : label T.chains a ≠ label T.chains b := fun h => hb (h.symm.trans ha)
      exact ⟨b,List.mem_cons_of_mem a p.start_mem_support,hb,
        (hd.2.resolve_left hab).resolve_left hb,reachable_edge harc⟩

private theorem uncoveredTailArc_reach_original {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {a b : V} (h : Reachable (T.uncoveredTailArc H) a b) : Reachable T.G a b :=
  (reachable_augment_iff T.G _ (T.augmentation_legal hH) a b).mp
    (reachable_mono (fun _ _ e => e.2) h)

private theorem new_saturation_has_uncoveredTailArc_exit {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u v w : V} (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none)
    (huw : (u,w) ∈ T.unsaturated H)
    (hsat : T.distance (insert (u,v) H) u w = T.endpointFloor u w) :
    Reachable (T.uncoveredTailArc H) v w := by
  have himp := (Finset.mem_filter.mp huw).1
  have hreach := (T.important_spec himp).1
  obtain ⟨p,hp,hmin⟩ := T.distance_spec (insert (u,v) H) hreach
  have hcount := hmin.trans hsat
  have ho : ¬Allowed (T.graph H u) p := by
    intro hp'
    exact (Nat.not_lt_of_ge ((T.distance_le_walk H hreach p hp').trans_eq hcount))
      (Finset.mem_filter.mp huw).2
  obtain ⟨h,l,r,hform,_,_,hr⟩ := T.improved_walk_insertion_decomposition hH he p hp ho
  obtain ⟨c,hc⟩ := T.important_covered himp
  obtain ⟨x,hx,hxc,hfirst,hxreach⟩ := T.exists_first_covered_uncoveredTailArc r hr hv (by simp [hc])
  have hxp : x ∈ p.support := by
    rw [hform,Walk.mem_support_append_iff]
    exact Or.inr (List.mem_cons_of_mem u hx)
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hxc
  have hmem := (T.mem_chainSet p i).mpr ⟨x,hxp,hi⟩
  rw [T.chainSet_eq_endpoints_of_saturated p hcount] at hmem
  have hlabels : label T.chains u = some i ∨ label T.chains w = some i := by simpa using hmem
  rcases hlabels with hu | hw
  · have hxu : x = u := hfirst.symm.trans
      ((first_constant T.chains u x u (hi.trans hu.symm)).trans (T.first_self u))
    have hvu : Reachable T.G v u := hxu ▸ T.uncoveredTailArc_reach_original hH hxreach
    have he' := (mem_candidates T.G _).mp he
    exact (he'.1 ((acyclic_iff_reachable_antisymm T.G).mp T.acyclic u v he'.2 hvu)).elim
  · have hxw : x = w := hfirst.symm.trans
      ((first_constant T.chains u x w (hi.trans hw.symm)).trans (T.important_spec himp).2)
    exact hxw ▸ hxreach

/-- A first covered exit from the inserted uncovered head gives a
saturating route in the tail's important row. -/
theorem existing_exit_saturated_on_insert (H : Finset (V × V))
    {u v w : V} (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none)
    (hwi : (u,w) ∈ T.important) (hr : Reachable (T.uncoveredTailArc H) v w) :
    T.distance (insert (u,v) H) u w = T.endpointFloor u w := by
  obtain ⟨p,hp⟩ := hr
  let J := insert (u,v) H
  have hp' := T.uncoveredTailArc_allowed H p hp (T.important_spec hwi).2
  have ha : (⊤ : SimpleGraph V).Adj u v := by simpa using ((mem_candidates T.G _).mp he).1
  let q : DWalk u w := .cons ha p
  have hq : Allowed (T.graph J u) q := by
    change Allowed (T.graph J u) (.cons ha p)
    apply (allowed_cons (T.graph J u) ha p).mpr
    refine ⟨⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),Or.inr (Or.inl hv)⟩,
      allowed_mono (T.graph_mono (Finset.subset_insert _ _) u) hp'⟩
  have hset : T.chainSet q = (label T.chains u).toFinset ∪ (label T.chains w).toFinset := by
    rw [← T.uncoveredTailArc_chainSet H p hp]
    ext i
    simp only [T.mem_chainSet,Finset.mem_union,Option.mem_toFinset,Option.mem_def]
    constructor
    · rintro ⟨x,hx,hi⟩
      change x ∈ u :: p.support at hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact Or.inl hi
      · exact Or.inr ⟨x,hm,hi⟩
    · rintro (hi | ⟨x,hx,hi⟩)
      · exact ⟨u,q.start_mem_support,hi⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,hi⟩
  have hdist := T.distance_le_walk J (T.important_spec hwi).1 q hq
  have hcost : T.count q = T.endpointFloor u w := congrArg Finset.card hset
  exact (hdist.trans_eq hcost).antisymm (T.endpointFloor_le_distance J (T.important_spec hwi).1)

/-- An uncovered-head candidate is positive exactly when its head can
reach a first covered exit whose cell in the tail's row is unsaturated. -/
theorem positive_uncovered_iff_unsat_exit {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u v : V} (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none) :
    T.potential (insert (u,v) H) < T.potential H ↔
      ∃ w, (u,w) ∈ T.unsaturated H ∧ Reachable (T.uncoveredTailArc H) v w := by
  constructor
  · intro h
    obtain ⟨w,hw,hs⟩ := T.positive_choice_new_saturation hH he h
    exact ⟨w,hw,T.new_saturation_has_uncoveredTailArc_exit hH he hv hw hs⟩
  · rintro ⟨w,hw,hr⟩
    obtain ⟨hw',hbound⟩ := Finset.mem_filter.mp hw
    apply Finset.sum_lt_sum (fun st _ => T.distance_antitone st.1 st.2 (Finset.subset_insert _ _))
    exact ⟨(u,w),hw',by
      rw [T.existing_exit_saturated_on_insert H he hv hw' hr]
      exact hbound⟩

/-- A newly positive uncovered-head candidate must have acquired an
actual new dark-tail route to an important still-unsaturated exit.
This concerns reactivation from zero marginal, rather than arbitrary
increases of an already positive marginal. -/
theorem reactivation_uncovered_requires_new_exit {A B : Finset (V × V)}
    (hA : A ⊆ candidates T.G) (hB : B ⊆ candidates T.G) (hab : A ⊆ B)
    {u v : V} (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none)
    (hzero : T.potential (insert (u,v) A) = T.potential A)
    (hpos : T.potential (insert (u,v) B) < T.potential B) :
    ∃ w, (u,w) ∈ T.unsaturated B ∧ Reachable (T.uncoveredTailArc B) v w ∧
      ¬Reachable (T.uncoveredTailArc A) v w := by
  obtain ⟨w,hw,hnew⟩ := (T.positive_uncovered_iff_unsat_exit hB he hv).mp hpos
  refine ⟨w,hw,hnew,?_⟩
  intro hold
  have hc := (T.positive_uncovered_iff_unsat_exit hA he hv).mpr
    ⟨w,T.unsaturated_antitone hab hw,hold⟩
  exact (Nat.ne_of_lt hc) hzero

/-- A saturated important pair from an uncovered tail can be realized
by an original or added walk whose only covered vertex is its head. -/
theorem uncovered_important_saturated_iff_exit_walk {H : Finset (V × V)}
    {x w : V} (hx : label T.chains x = none) (hxw : (x,w) ∈ T.important) :
    T.distance H x w = T.endpointFloor x w ↔ Reachable (T.uncoveredTailArc H) x w := by
  obtain ⟨c,hc⟩ := T.important_covered hxw
  have hreach := (T.important_spec hxw).1
  constructor
  · intro he
    obtain ⟨p,hp,hcount⟩ := T.distance_spec H hreach
    obtain ⟨z,hz,hzc,hfirst,hr⟩ := T.exists_first_covered_uncoveredTailArc p hp hx (by simp [hc])
    have hs := T.chainSet_eq_endpoints_of_saturated p (hcount.trans he)
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hzc
    have hm := (T.mem_chainSet p i).mpr ⟨z,hz,hi⟩
    have hlabel : label T.chains w = some i := by simpa [hs,hx] using hm
    have heq : z = w := hfirst.symm.trans
      ((first_constant T.chains x z w (hi.trans hlabel.symm)).trans (T.important_spec hxw).2)
    exact heq ▸ hr
  · rintro ⟨p,hp⟩
    have hd := T.distance_le_walk H hreach p
      (T.uncoveredTailArc_allowed H p hp (T.important_spec hxw).2)
    apply Nat.le_antisymm _ (T.endpointFloor_le_distance H hreach)
    simpa only [count,T.uncoveredTailArc_chainSet H p hp,endpointFloor,hx,Option.toFinset_none,Finset.empty_union]
      using hd

/-- A one-edge reactivation of a zero-gain uncovered-head candidate has
a witness in the changed edge's own row. The intervening edge actually
saturates that witness in both rows. The reactivated head already reached
the intervening edge's uncovered tail by old uncovered-tail arcs. -/
theorem reactivation_charges_new_exit_of_intervening_edge {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {u v x y : V}
    (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none)
    (hf : (x,y) ∈ candidates T.G)
    (hzero : T.potential (insert (u,v) H) = T.potential H)
    (hreact : T.potential (insert (u,v) (insert (x,y) H)) < T.potential (insert (x,y) H)) :
    label T.chains x = none ∧ Reachable (T.uncoveredTailArc H) v x ∧
      ∃ w, (u,w) ∈ T.unsaturated (insert (x,y) H) ∧
        (v,w) ∈ T.unsaturated H \ T.unsaturated (insert (x,y) H) ∧ (x,w) ∈ T.retiringExits H (x,y) := by
  let J := insert (x,y) H
  have hJ : J ⊆ candidates T.G := Finset.insert_subset hf hH
  obtain ⟨w,hw,⟨p,hp⟩,hn⟩ := T.reactivation_uncovered_requires_new_exit hH hJ
    (Finset.subset_insert _ _) he hv hzero hreact
  have huw := (Finset.mem_filter.mp hw).1
  have hvw := T.important_inherits huw ((mem_candidates T.G _).mp he).2
    (T.uncoveredTailArc_reach_original hJ ⟨p,hp⟩)
  have hvnew := (T.uncovered_important_saturated_iff_exit_walk hv hvw).mpr ⟨p,hp⟩
  have hvold : T.endpointFloor v w < T.distance H v w := by
    by_contra hs
    apply hn
    apply (T.uncovered_important_saturated_iff_exit_walk hv hvw).mp
    exact (Nat.le_of_not_gt hs).antisymm
      (T.endpointFloor_le_distance H (T.important_spec hvw).1)
  have hretired : (v,w) ∈ T.unsaturated H \ T.unsaturated J := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨hvw,hvold⟩,fun ha => (Nat.ne_of_gt (Finset.mem_filter.mp ha).2) hvnew⟩
  have hparent := T.uncoveredTailArc_allowed J p hp (T.important_spec hvw).2
  have hnot : ¬Allowed (T.graph H v) p := fun h =>
    hn ⟨p,fun d hd => ⟨(hp d hd).1,(h d hd).1⟩⟩
  obtain ⟨h,l,r,hform,hl,_,hr⟩ := T.improved_walk_insertion_decomposition hH hf p hparent hnot
  rw [hform] at hp
  obtain ⟨hl',hr'⟩ := (allowed_append (T.uncoveredTailArc J) l (.cons h r)).mp hp
  have hx := ((allowed_cons (T.uncoveredTailArc J) h r).mp hr').1.1
  have hpref : Reachable (T.uncoveredTailArc H) v x := ⟨l,fun d hd => ⟨(hl' d hd).1,(hl d hd).1⟩⟩
  have htail : Reachable (T.uncoveredTailArc J) x w := ⟨.cons h r,hr'⟩
  have hux := reachable_trans ((mem_candidates T.G _).mp he).2 (T.uncoveredTailArc_reach_original hH hpref)
  have hxw := T.important_inherits huw hux (T.uncoveredTailArc_reach_original hJ htail)
  have hnew := (T.uncovered_important_saturated_iff_exit_walk hx hxw).mpr htail
  have hreach := (T.important_spec hxw).1
  have hb : T.endpointFloor x w < T.distance H x w := by
    by_contra hn'
    have hs := (Nat.le_of_not_gt hn').antisymm (T.endpointFloor_le_distance H hreach)
    have ht := (T.uncovered_important_saturated_iff_exit_walk hx hxw).mp hs
    exact hn (reachable_trans hpref ht)
  have hne : x ≠ w := by
    intro heq
    exact ((Option.ne_none_iff_exists'.mpr (T.important_covered hxw)) (heq ▸ hx)).elim
  exact ⟨hx,hpref,w,hw,hretired,Finset.mem_filter.mpr ⟨
    (mem_candidates T.G _).mpr ⟨hne,hreach⟩, rfl, Finset.mem_filter.mpr ⟨hxw,hb⟩, hnew⟩⟩


/-- At a covered head, positivity is equivalent to the candidate itself
being an unsaturated important pair. -/
theorem positive_covered_iff_unsaturated {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {u v : V} (he : (u,v) ∈ candidates T.G) (hv : label T.chains v ≠ none) :
    T.potential (insert (u,v) H) < T.potential H ↔ (u,v) ∈ T.unsaturated H := by
  constructor
  · exact T.positive_covered_choice hH he hv
  · intro hu
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hu
    apply Finset.sum_lt_sum (fun st _ => T.distance_antitone st.1 st.2 (Finset.subset_insert _ _))
    exact ⟨(u,v),hi,by rwa [T.direct_important_candidate_saturated H he hi]⟩

/-- In a single insertion, only an edge out of an uncovered vertex can
turn an initially zero marginal into a positive one. The reactivated
candidate must also have an uncovered head. -/
theorem reactivation_requires_uncovered_endpoints {H : Finset (V × V)}
    (hH : H ⊆ candidates T.G) {u v x y : V}
    (he : (u,v) ∈ candidates T.G) (hf : (x,y) ∈ candidates T.G)
    (hzero : T.potential (insert (u,v) H) = T.potential H)
    (hreact : T.potential (insert (u,v) (insert (x,y) H)) < T.potential (insert (x,y) H)) :
    label T.chains v = none ∧ label T.chains x = none := by
  have hv : label T.chains v = none := by
    by_contra hn
    have hnew := (T.positive_covered_iff_unsaturated (Finset.insert_subset hf hH) he hn).mp hreact
    have hold := T.unsaturated_antitone (Finset.subset_insert _ _) hnew
    exact (Nat.ne_of_lt ((T.positive_covered_iff_unsaturated hH he hn).mpr hold)) hzero
  exact ⟨hv,(T.reactivation_charges_new_exit_of_intervening_edge hH he hv hf hzero hreact).1⟩

/-- Count one reactivation event per head and insertion, even when many
different tails into that head acquire positive gain at the same time. -/
noncomputable def reactivatedHeads (H : Finset (V × V)) (f : V × V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ u, (u,v) ∈ candidates T.G ∧
    T.potential (insert (u,v) H) = T.potential H ∧
    T.potential (insert (u,v) (insert f H)) < T.potential (insert f H))

noncomputable def uncoveredUnsaturated (H : Finset (V × V)) : Finset (V × V) := by
  classical
  exact (T.unsaturated H).filter (fun p => label T.chains p.1 = none)

theorem uncoveredUnsaturated_antitone {H J : Finset (V × V)} (hHJ : H ⊆ J) :
    T.uncoveredUnsaturated J ⊆ T.uncoveredUnsaturated H := by
  intro a ha
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨T.unsaturated_antitone hHJ hi,hc⟩

/-- In one insertion, different reactivated heads are supported by
different newly saturated demands, since the head is the demand source. -/
theorem reactivatedHeads_subset_new_sources {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {f : V × V} (hf : f ∈ candidates T.G) :
    T.reactivatedHeads H f ⊆
      (T.uncoveredUnsaturated H \ T.uncoveredUnsaturated (insert f H)).image Prod.fst := by
  rcases f with ⟨x,y⟩
  intro v hv
  obtain ⟨u,he,hzero,hnew⟩ := (Finset.mem_filter.mp hv).2
  have hv' := (T.reactivation_requires_uncovered_endpoints hH he hf hzero hnew).1
  obtain ⟨_,_,w,_,hvw,_⟩ := T.reactivation_charges_new_exit_of_intervening_edge
    hH he hv' hf hzero hnew
  obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hvw
  exact Finset.mem_image.mpr ⟨(v,w),Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨hb,hv'⟩,fun hm => ha (Finset.mem_filter.mp hm).1⟩,rfl⟩

/-- Reactivation counts summed over both heads and actual rounds spend
distinct previously unsaturated demands in uncovered rows. -/
theorem sum_reactivatedHeads_le (H : ℕ → Finset (V × V)) (f : ℕ → V × V)
    (hlegal : ∀ i, H i ⊆ candidates T.G) (hf : ∀ i, f i ∈ candidates T.G)
    (hstep : ∀ i, H (i+1) = insert (f i) (H i)) (r : ℕ) :
    (∑ i ∈ Finset.range r,(T.reactivatedHeads (H i) (f i)).card) +
      (T.uncoveredUnsaturated (H r)).card ≤ (T.uncoveredUnsaturated (H 0)).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hs : T.uncoveredUnsaturated (H (r+1)) ⊆ T.uncoveredUnsaturated (H r) := by
      rw [hstep]
      exact T.uncoveredUnsaturated_antitone (Finset.subset_insert _ _)
    have hd := (Finset.card_le_card (T.reactivatedHeads_subset_new_sources (hlegal r) (hf r))).trans
      Finset.card_image_le
    rw [← hstep, Finset.card_sdiff_of_subset hs] at hd
    have hc := Finset.card_le_card hs
    omega


private theorem covered_dart_head_is_end {H : Finset (V × V)} {a b : V}
    (q : DWalk a b) (hq : Allowed (T.uncoveredTailArc H) q)
    {d : (⊤ : SimpleGraph V).Dart} (hd : d ∈ q.darts) (hc : label T.chains d.snd ≠ none) :
    d.snd = b := by
  induction q with
  | nil => simp at hd
  | @cons a v b h q ih =>
    have hq' := ((allowed_cons (T.uncoveredTailArc H) h q).mp hq).2
    rw [Walk.darts_cons,List.mem_cons] at hd
    rcases hd with hd | hd
    · subst d
      cases q with
      | nil => rfl
      | @cons v w b h' p =>
        exact (hc ((allowed_cons (T.uncoveredTailArc H) h' p).mp hq').1.1).elim
    · exact ih hq' hd

/-- If all new uncovered-tail edges end at covered heads, a previously
zero-gain uncovered-head candidate only retires exits at those heads. -/
theorem previously_zero_retires_new_covered_heads {A B : Finset (V × V)}
    (hA : A ⊆ candidates T.G) (hB : B ⊆ candidates T.G) (hAB : A ⊆ B)
    (heads : Finset V) (hcovered : ∀ w ∈ heads, label T.chains w ≠ none)
    (hnew : ∀ f ∈ B \ A, label T.chains f.1 = none → f.2 ∈ heads)
    {u v : V} (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none)
    (hzero : T.potential (insert (u,v) A) = T.potential A) :
    T.retiringExits B (u,v) ⊆ heads.image (fun w => (u,w)) := by
  classical
  rintro ⟨a,w⟩ hw
  obtain ⟨_,ha,hu,hs⟩ := Finset.mem_filter.mp hw
  change a = u at ha
  subst a
  obtain ⟨p,hp⟩ := T.new_saturation_has_uncoveredTailArc_exit hB he hv hu hs
  apply Finset.mem_image.mpr
  refine ⟨w,?_,rfl⟩
  by_contra hnot
  have hold : Allowed (T.uncoveredTailArc A) p := by
    intro d hd
    obtain ⟨hlabel,hedge⟩ := hp d hd
    refine ⟨hlabel,?_⟩
    rcases hedge with hg | hg
    · exact Or.inl hg
    rcases Finset.mem_union.mp hg with hbase | hm
    · exact Or.inr (Finset.mem_union_left _ hbase)
    · by_cases ha : d.toProd ∈ A
      · exact Or.inr (Finset.mem_union_right _ ha)
      · have hh := hnew d.toProd (Finset.mem_sdiff.mpr ⟨hm,ha⟩) hlabel
        have hend := T.covered_dart_head_is_end p hp hd (hcovered d.snd hh)
        exact (hnot (hend ▸ hh)).elim
  exact (Nat.ne_of_lt
    ((T.positive_uncovered_iff_unsat_exit hA he hv).mpr ⟨w,T.unsaturated_antitone hAB hu,p,hold⟩))
    hzero

/-- A formerly zero uncovered-head candidate has only one possible
retiring exit after a single covered head becomes newly accessible from
uncovered tails, as long as no other such additions occur. -/
theorem one_new_covered_head_substitution {A B : Finset (V × V)}
    (hA : A ⊆ candidates T.G) (hB : B ⊆ candidates T.G) (hAB : A ⊆ B)
    {w u v : V} (hw : label T.chains w ≠ none)
    (hnew : ∀ f ∈ B \ A, label T.chains f.1 = none → f.2 = w)
    (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none)
    (hzero : T.potential (insert (u,v) A) = T.potential A)
    (hpos : T.potential (insert (u,v) B) < T.potential B)
    (hbest : ∀ f ∈ candidates T.G, T.potential (insert (u,v) B) ≤ T.potential (insert f B)) :
    (u,w) ∈ candidates T.G ∧
    ∀ st ∈ T.important, T.distance (insert (u,w) B) st.1 st.2 =
      T.distance (insert (u,v) B) st.1 st.2 := by
  classical
  have hsub : T.retiringExits B (u,v) ⊆ {(u,w)} := by
    simpa only [Finset.image_singleton] using
      T.previously_zero_retires_new_covered_heads hA hB hAB {w}
        (fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hw)
        (fun f hf hn => Finset.mem_singleton.mpr (hnew f hf hn)) he hv hzero
  obtain ⟨st,hst,hdrop⟩ := T.exists_improved_pair hpos
  obtain ⟨f,hf,_⟩ := T.retiringExit_of_improvement hB he hv hst hdrop
  have hf' : f = (u,w) := Finset.mem_singleton.mp (hsub hf)
  subst f
  have heq := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hf)
  exact ⟨(Finset.mem_filter.mp hf).1,T.unique_retiringExit_maximizer hB he hv heq hbest⟩


/-- Only uncovered-tail membership matters for an uncovered-tail arc. -/
theorem uncoveredTailArc_mono {H J : Finset (V × V)}
    (hHJ : ∀ f ∈ H, label T.chains f.1 = none → f∈J) :
    ∀ a b, T.uncoveredTailArc H a b → T.uncoveredTailArc J a b := by
  intro a b h
  refine ⟨h.1,?_⟩
  rcases h.2 with hg | hHi
  · exact Or.inl hg
  · exact Or.inr ((Finset.mem_union.mp hHi).elim (Finset.mem_union_left _)
      (fun hf => Finset.mem_union_right _ (hHJ (a,b) hf h.1)))

/-- Covered-tail insertions preserve the uncovered-tail arcs. -/
theorem uncoveredTailArc_union_le {H F : Finset (V × V)}
    (hF : ∀ f ∈ F, label T.chains f.1 ≠ none) :
    ∀ a b, T.uncoveredTailArc (H∪F) a b → T.uncoveredTailArc H a b :=
  T.uncoveredTailArc_mono (fun f hf hd =>
    (Finset.mem_union.mp hf).resolve_right (fun h => hF f h hd))

/-- Covered-tail additions can only shrink the set of retiring exits
available to a fixed uncovered-head candidate. -/
theorem retiringExits_antitone_covered_tail {H F : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hF : F ⊆ candidates T.G)
    (hcovered : ∀ f ∈ F, label T.chains f.1 ≠ none)
    {u v : V} (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none) :
    T.retiringExits (H∪F) (u,v) ⊆ T.retiringExits H (u,v) := by
  rintro ⟨a,w⟩ hw
  obtain ⟨hla,ha,hunsat,hsat⟩ := Finset.mem_filter.mp hw
  change a = u at ha
  subst a
  have hreach := T.new_saturation_has_uncoveredTailArc_exit
    (Finset.union_subset hH hF) he hv hunsat hsat
  have hreach' := reachable_mono (T.uncoveredTailArc_union_le hcovered) hreach
  have hunsat' := T.unsaturated_antitone Finset.subset_union_left hunsat
  exact Finset.mem_filter.mpr ⟨hla,rfl,hunsat',
    T.existing_exit_saturated_on_insert H he hv (Finset.mem_filter.mp hunsat').1 hreach'⟩

/-- The retiring exits give an exact substitute for an uncovered-head
insertion on important distances after any common covered-tail additions. -/
theorem uncovered_choice_replace_under_covered_tail_additions {H F : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hF : F ⊆ candidates T.G)
    (hcovered : ∀ f ∈ F, label T.chains f.1 ≠ none)
    {u v : V} (he : (u,v) ∈ candidates T.G) (hv : label T.chains v = none)
    {st : V × V} (himp : st ∈ T.important) :
    T.distance ((H∪F)∪T.retiringExits H (u,v)) st.1 st.2 =
      T.distance (insert (u,v) (H∪F)) st.1 st.2 := by
  let B := H∪F
  let Q := T.retiringExits H (u,v)
  have hB : B ⊆ candidates T.G := Finset.union_subset hH hF
  have hQ : Q ⊆ candidates T.G := fun _ hf => (Finset.mem_filter.mp hf).1
  have hsub : B ∪ T.retiringExits B (u,v) ⊆ B∪Q :=
    Finset.union_subset_union (Finset.Subset.refl _)
      (T.retiringExits_antitone_covered_tail hH hF hcovered he hv)
  apply Nat.le_antisymm
  · exact (T.distance_antitone st.1 st.2 hsub).trans
      (T.retiringExits_distances_le hB he hv himp)
  · have hIns : insert (u,v) H ⊆ insert (u,v) B :=
      Finset.insert_subset_insert _ Finset.subset_union_left
    have hs (f : V × V) (hf : f∈Q) :
        f∈T.important ∧ T.distance (insert (u,v) B) f.1 f.2 = T.endpointFloor f.1 f.2 := by
      obtain ⟨_,_,hu,hh⟩ := Finset.mem_filter.mp hf
      have hi := (Finset.mem_filter.mp hu).1
      exact ⟨hi,T.saturated_mono hIns (T.important_spec hi).1 hh⟩
    have hsame := T.union_of_saturated_important_eq (Finset.insert_subset he hB)
      hQ hs st.1 st.2
    have hle : B∪Q ⊆ insert (u,v) B ∪ Q :=
      Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
    exact hsame.symm.trans_le (T.distance_antitone st.1 st.2 hle)

end GreedyShortcuts.ChainDistance.Context
