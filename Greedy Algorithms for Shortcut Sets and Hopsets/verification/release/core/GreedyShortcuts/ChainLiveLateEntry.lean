import GreedyShortcuts.ChainGuard
import GreedyShortcuts.ChainExcessPotential
import GreedyShortcuts.ChainPrefix
import GreedyShortcuts.ChainSaturatedRedundancy

/-! Any rejected dart of a minimum rebased route has an unsaturated suffix
demand at its tail. The dart enters a third chain, which a saturated
replacement would remove entirely. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths ChainFirst
open LinearDistancePreservers.ConsistentTiebreaking
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- Isolate the final dart of an old walk that fails a second edge test. -/
theorem last_disallowed_split {A B : V → V → Prop} {u t : V}
    (q : DWalk u t) (hq : Allowed A q) (hbad : ¬ Allowed B q) :
    ∃ a b, ∃ (p : DWalk u a) (h : (⊤ : SimpleGraph V).Adj a b) (r : DWalk b t),
      q = p.append (.cons h r) ∧ A a b ∧ ¬ B a b ∧ Allowed B r := by
  classical
  induction q with
  | nil => exact False.elim (hbad (allowed_nil _ _))
  | @cons u v t h q ih =>
    have hqa := (allowed_cons A h q).mp hq
    by_cases hqb : Allowed B q
    · refine ⟨u,v,.nil,h,q,rfl,hqa.1,?_,hqb⟩
      exact fun huv => hbad ((allowed_cons B h q).mpr ⟨huv,hqb⟩)
    · obtain ⟨a,b,p,hab,r,heq,hA,hB,hr⟩ := ih hqa.2 hqb
      exact ⟨a,b,.cons h p,hab,r,by rw [Walk.cons_append,← heq],hA,hB,hr⟩

private theorem endpointSet_subset {a t : V} (q : DWalk a t) :
    (label T.chains a).toFinset ∪ (label T.chains t).toFinset ⊆ T.chainSet q := by
  intro c hc
  rcases Finset.mem_union.mp hc with ha | ht
  · exact (T.mem_chainSet q c).mpr ⟨a,q.start_mem_support,by simpa using ha⟩
  · exact (T.mem_chainSet q c).mpr ⟨t,q.end_mem_support,by simpa using ht⟩

private theorem endpointFloor_lt_count_of_other_label {a t : V} (q : DWalk a t) {c : I}
    (hc : c ∈ T.chainSet q) (ha : label T.chains a ≠ some c) (ht : label T.chains t ≠ some c) :
    T.endpointFloor a t < T.count q := by
  have hex : c ∉ (label T.chains a).toFinset ∪ (label T.chains t).toFinset := by
    simpa only [Finset.mem_union,Option.mem_toFinset,Option.mem_def,not_or] using And.intro ha ht
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨T.endpointSet_subset q,fun h => hex (h.symm ▸ hc)⟩)

/-- Every dart in a minimum rebased route rejected by the original source
starts an unsaturated demand to the important target. -/
theorem rejected_dart_unsaturated {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u a b t : V} (hsu : Reachable T.G s u) (hst : (s,t) ∈ T.important)
    (p : DWalk u a) (he : (⊤ : SimpleGraph V).Adj a b) (r : DWalk b t)
    (hq : Allowed (T.graph H u) (p.append (.cons he r)))
    (hmin : T.count (p.append (.cons he r)) = T.distance H u t)
    (hnb : ¬ T.graph H s a b) :
    (a,t) ∈ T.unsaturated H := by
  classical
  have hparts := (allowed_append _ _ _).mp hq
  have hab := ((allowed_cons _ he r).mp hparts.2).1
  have hd : label T.chains a ≠ label T.chains b := fun h => hnb ⟨hab.1,Or.inl h⟩
  have hb : label T.chains b ≠ none := fun h => hnb ⟨hab.1,Or.inr (Or.inl h)⟩
  have hfirst : first T.chains u b = b := hab.2.resolve_left hd |>.resolve_left hb
  obtain ⟨c,hbc⟩ := Option.ne_none_iff_exists'.mp hb
  have reach {x y : V} (q : DWalk x y) (hq : Allowed (T.graph H u) q) : Reachable T.G x y :=
    (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      ⟨q,allowed_mono (fun _ _ h => h.1) hq⟩
  have hut := reach _ hq
  have hat := reach _ hparts.2
  have hut' := T.important_inherits hst hsu hut
  have hat' := T.important_inherits hut' (reach p hparts.1) hat
  have ht : label T.chains t ≠ some c := by
    intro htc
    have hfirst' := (first_constant T.chains u t b (htc.trans hbc.symm)).trans hfirst
    have htb := (T.important_spec hut').2.symm.trans hfirst'
    subst t
    exact hnb ⟨hab.1,Or.inr (Or.inr (T.important_spec hst).2)⟩
  have hc : c ∈ T.chainSet (.cons he r) := (T.mem_chainSet _ c).mpr
    ⟨b,List.mem_cons_of_mem _ r.start_mem_support,hbc⟩
  have hless := T.endpointFloor_lt_count_of_other_label (.cons he r) hc
    (fun ha => hd (ha.trans hbc.symm)) ht
  apply Finset.mem_filter.mpr
  refine ⟨hat',?_⟩
  by_contra hlt
  have hsat := le_antisymm (Nat.le_of_not_gt hlt) (T.endpointFloor_le_distance H hat)
  obtain ⟨w,hw,hwc⟩ := T.distance_spec H hat
  have hwfloor := hwc.trans hsat
  have hwu := T.saturated_route_transfer_legal hH hut' hat' w hw hwfloor
  have hnew := (allowed_append _ _ _).mpr ⟨hparts.1,hwu⟩
  have holdCost := T.count_append_exact hH p (.cons he r) hq
  have hnewCost := T.count_append_exact hH p w hnew
  have hminimum := T.distance_le_walk H hut (p.append w) hnew
  rw [hmin] at holdCost
  rw [hwfloor] at hnewCost
  have hshort : T.count (p.append w) + (label T.chains a).toFinset.card <
      T.distance H u t + (label T.chains a).toFinset.card := calc
    _ = T.count p + T.endpointFloor a t := hnewCost
    _ < T.count p + T.count (.cons he r) := Nat.add_lt_add_left hless _
    _ = _ := holdCost.symm
  exact (Nat.not_lt_of_ge hminimum) (Nat.lt_of_add_lt_add_right hshort)

/-- The guard has the actual last rejected dart as witness, with an
unsaturated demand from its outside tail to the important window target. -/
theorem distance_guard_dichotomy_unsaturated {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u t : V} (hsu : Reachable T.G s u) (hut : Reachable T.G u t) (hst : (s,t) ∈ T.important) :
    T.distance H s t ≤ T.distance H s u + T.distance H u t ∨
    ∃ z a b, (s,z) ∈ T.important ∧ T.LateEntryWitness s z t a b ∧ (a,t) ∈ T.unsaturated H ∧
      ¬ Reachable T.G u z ∧ T.distance H s t + 1 ≤ T.distance H s z + T.distance H u t := by
  classical
  obtain ⟨q,hq,hqc⟩ := T.distance_spec H hut
  by_cases hqs : Allowed (T.graph H s) q
  · obtain ⟨p,hp,hpc⟩ := T.distance_spec H hsu
    have hd := T.distance_le_walk H (reachable_trans hsu hut) (p.append q)
      ((allowed_append _ _ _).mpr ⟨hp,hqs⟩)
    have hc := T.count_append_le p q
    rw [hpc,hqc] at hc
    exact Or.inl (hd.trans hc)
  · obtain ⟨a,b,p,he,r,rfl,hab,hnb,hr⟩ := last_disallowed_split q hq hqs
    have haq : a ∈ (p.append (.cons he r)).support :=
      (Walk.mem_support_append_iff p _).mpr (Or.inl p.end_mem_support)
    have hsub : r.IsSubwalk (p.append (.cons he r)) :=
      (Walk.isSubwalk_cons r he).trans (Walk.isSubwalk_of_append_right rfl)
    obtain ⟨z,hz,hw,hn,hd⟩ := T.last_dart_guard hH hsu _ hq haq hab hnb r hsub hr
    exact Or.inr ⟨z,a,b,hz,hw,T.rejected_dart_unsaturated hH hsu hst p he r hq hqc hnb,
      hn,by simpa only [hqc] using hd⟩

/-- The witness has an unsaturated demand to an important intermediate
target on its way to the terminal target. The witness can be reused across
states until an insertion actually saturates that demand. -/
def LiveLateEntry (H : Finset (V × V)) (s z t : V) : Prop :=
  (s,z) ∈ T.important ∧ ∃ a b v, T.LateEntryWitness s z v a b ∧
    (s,v) ∈ T.important ∧ (a,v) ∈ T.unsaturated H ∧ Reachable T.G v t

theorem liveLateEntry_antitone {H J : Finset (V × V)} (hHJ : H ⊆ J)
    {s z t : V} (h : T.LiveLateEntry J s z t) : T.LiveLateEntry H s z t := by
  obtain ⟨hz,a,b,v,hw,hv,hu,ht⟩ := h
  exact ⟨hz,a,b,v,hw,hv,T.unsaturated_antitone hHJ hu,ht⟩

theorem lateEntry_of_live {H : Finset (V × V)} {s z t : V}
    (h : T.LiveLateEntry H s z t) : T.LateEntry s z t := by
  obtain ⟨hz,a,b,v,hw,_,_,ht⟩ := h
  exact T.lateEntry_mono ⟨hz,a,b,hw⟩ ht

end GreedyShortcuts.ChainDistance.Context
