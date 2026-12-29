import GreedyShortcuts.ChainCounting
import GreedyShortcuts.ChainHopCorrectness

/-! A genuine obstruction to source rebasing gives an earlier important target
with large normalized distance. This supplies no multiplicity or cubic-progress
bound, and never assumes hereditary optimality. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst ChainCover ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem last_disallowed_edge_with_tail {A B : V → V → Prop} {u t : V}
    (q : DWalk u t) (hq : Allowed A q) (hbad : ¬ Allowed B q) :
    ∃ a b, a ∈ q.support ∧ A a b ∧ ¬ B a b ∧ ∃ r : DWalk b t,r.IsSubwalk q ∧ Allowed B r := by
  classical
  induction q with
  | nil => exact False.elim (hbad (allowed_nil _ _))
  | @cons u v t ha q ih =>
    have hqa := (allowed_cons A ha q).mp hq
    by_cases hqb : Allowed B q
    · refine ⟨u,v,(Walk.cons ha q).start_mem_support,hqa.1,?_,q,(Walk.isSubwalk_rfl q).cons ha,hqb⟩
      intro huv
      exact hbad ((allowed_cons B ha q).mpr ⟨huv,hqb⟩)
    · obtain ⟨a,b,has,hab,hnb,r,hr,hbr⟩ := ih hqa.2 hqb
      exact ⟨a,b,List.mem_cons_of_mem _ has,hab,hnb,r,hr.cons ha,hbr⟩

theorem last_disallowed_edge {A B : V → V → Prop} {u t : V}
    (q : DWalk u t) (hq : Allowed A q) (hbad : ¬ Allowed B q) :
    ∃ a b, A a b ∧ ¬ B a b ∧ ∃ r : DWalk b t,r.IsSubwalk q ∧ Allowed B r := by
  obtain ⟨a,b,_,hab,hnb,r,hr,hbr⟩ := last_disallowed_edge_with_tail q hq hbad
  exact ⟨a,b,hab,hnb,r,hr,hbr⟩

variable (T : ChainDistance.Context V I)

/-- An outside tail reaches a later vertex of the entry chain, with a route
to the target, while missing the original first entry. -/
def LateEntryWitness (s z t a b : V) : Prop :=
  Reachable T.G s a ∧ Reachable T.G a b ∧ Reachable T.G z b ∧ Reachable T.G b t ∧
  ¬ Reachable T.G a z ∧ z ≠ b ∧ label T.chains z = label T.chains b ∧
  label T.chains a ≠ label T.chains b

/-- For source `s`, an outside tail can reach a later vertex `b` on the
chain of the earlier entry `z`, and `b` can still reach the target `t`.
All reachability in this relation is in the original graph. -/
def LateEntry (s z t : V) : Prop :=
  (s,z) ∈ T.important ∧ ∃ a b, T.LateEntryWitness s z t a b

theorem lateEntry_reachable {s z t : V} (h : T.LateEntry s z t) : Reachable T.G z t := by
  obtain ⟨_,_,_,_,_,hzb,hbt,_⟩ := h
  exact reachable_trans hzb hbt

theorem lateEntry_ne {s z t : V} (h : T.LateEntry s z t) : z ≠ t := by
  obtain ⟨_,_,b,_,_,hzb,hbt,_,hne,_⟩ := h
  intro hzt
  subst t
  exact hne ((acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hzb hbt)

theorem lateEntry_mono {s z t t' : V} (h : T.LateEntry s z t) (htt' : Reachable T.G t t') :
    T.LateEntry s z t' := by
  obtain ⟨hz,a,b,hsa,hab,hzb,hbt,hn,hne,he,hd⟩ := h
  exact ⟨hz,a,b,hsa,hab,hzb,reachable_trans hbt htt',hn,hne,he,hd⟩

/-- The last rejected dart supplies the same outside tail in the guard. -/
theorem last_dart_guard {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u t a b : V} (hsu : Reachable T.G s u) (q : DWalk u t)
    (hq : Allowed (T.graph H u) q) (haq : a ∈ q.support)
    (hab : T.graph H u a b) (hnb : ¬ T.graph H s a b)
    (r : DWalk b t) (hr : r.IsSubwalk q) (hbr : Allowed (T.graph H s) r) :
    ∃ z, (s,z) ∈ T.important ∧ T.LateEntryWitness s z t a b ∧
      ¬ Reachable T.G u z ∧ T.distance H s t+1 ≤ T.distance H s z+T.count q := by
  classical
  have hdiff : label T.chains a ≠ label T.chains b := by
    intro he; exact hnb ⟨hab.1,Or.inl he⟩
  have hcovered : label T.chains b ≠ none := by
    intro he; exact hnb ⟨hab.1,Or.inr (Or.inl he)⟩
  have hfirst : first T.chains u b = b := hab.2.resolve_left hdiff |>.resolve_left hcovered
  have hnfirst : first T.chains s b ≠ b := by
    intro he; exact hnb ⟨hab.1,Or.inr (Or.inr he)⟩
  obtain ⟨c,hbc⟩ := Option.ne_none_iff_exists'.mp hcovered
  have hbq : b ∈ q.support :=
    (Walk.isSubwalk_iff_support_isInfix.mp hr).subset r.start_mem_support
  have haug : Allowed (augment T.G (T.base ∪ H)) q :=
    allowed_mono (fun _ _ h => h.1) hq
  have hreach (x : V) (hx : x ∈ q.support) : Reachable T.G u x :=
    (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      ⟨q.takeUntil x hx,allowed_subwalk haug (q.isSubwalk_takeUntil hx)⟩
  have hua := hreach a haq
  have hub : Reachable T.G u b :=
    hreach b hbq
  have hsb := reachable_trans hsu hub
  have hf := first_spec T.chains T.disjoint s b hsb hcovered
  let z := first T.chains s b
  have hzc : label T.chains z = some c := hf.2.2.trans hbc
  have hbt : Reachable T.G b t :=
    (reachable_augment_iff T.G _ (T.augmentation_legal hH) _ _).mp
      ⟨r,allowed_mono (fun _ _ h => h.1) hbr⟩
  have hnuz : ¬ Reachable T.G u z := by
    intro huz
    have huf := first_spec T.chains T.disjoint u z huz (by simp [hzc])
    have he : first T.chains u z = b :=
      (first_constant T.chains u z b hf.2.2).trans hfirst
    rw [he] at huf
    have heq : z = b := (acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hf.2.1 huf.2.1
    exact hnfirst heq
  obtain ⟨p,hp,hpc⟩ := T.distance_spec H hf.1
  obtain ⟨w,hw,hw4,hwc⟩ := internal_short T hH hf.2.1 hzc hbc
  have hw' : Allowed (T.graph H s) w := T.allowed_internal w hw hwc
  have hall := (allowed_append _ _ _).mpr
    ⟨(allowed_append _ _ _).mpr ⟨hp,hw'⟩,hbr⟩
  have hdist := T.distance_le_walk H (reachable_trans hf.1 (reachable_trans hf.2.1 hbt))
    ((p.append w).append r) hall
  have hcount := T.count_append_covered (p.append w) r hbc
  rw [T.count_append_internal p w hwc,hpc] at hcount
  have hsub := T.count_subwalk hr
  have harb := (reachable_augment_iff T.G _ (T.augmentation_legal hH) a b).mp (reachable_edge hab.1)
  refine ⟨z,T.first_important hsb hbc,⟨reachable_trans hsu hua,harb,hf.2.1,hbt,?_,hnfirst,hf.2.2,hdiff⟩,
    hnuz,by dsimp only [z]; omega⟩
  exact fun haz => hnuz (reachable_trans hua haz)

/-- A failed splice yields a late-entry guard and a precise distance loss. -/
theorem incompatible_guard_late_entry {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u t : V} (hsu : Reachable T.G s u) (q : DWalk u t)
    (hq : Allowed (T.graph H u) q) (hbad : ¬ Allowed (T.graph H s) q) :
    ∃ z, T.LateEntry s z t ∧
      ¬ Reachable T.G u z ∧ T.distance H s t+1 ≤ T.distance H s z+T.count q := by
  obtain ⟨a,b,haq,hab,hnb,r,hr,hbr⟩ := last_disallowed_edge_with_tail q hq hbad
  obtain ⟨z,hz,hw,hn,hgap⟩ := T.last_dart_guard hH hsu q hq haq hab hnb r hr hbr
  exact ⟨z,⟨hz,a,b,hw⟩,hn,hgap⟩

theorem incompatible_guard {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u t : V} (hsu : Reachable T.G s u) (q : DWalk u t)
    (hq : Allowed (T.graph H u) q) (hbad : ¬ Allowed (T.graph H s) q) :
    ∃ z, (s,z) ∈ T.important ∧ Reachable T.G s z ∧ Reachable T.G z t ∧
      ¬ Reachable T.G u z ∧ T.distance H s t+1 ≤ T.distance H s z+T.count q := by
  obtain ⟨z,hz,hn,hgap⟩ := T.incompatible_guard_late_entry hH hsu q hq hbad
  exact ⟨z,hz.1,(T.important_spec hz.1).1,T.lateEntry_reachable hz,hn,hgap⟩

/-- A cheap rebased minimum either gives a true triangle inequality, or a
high-distance earlier important guard. This is only a dichotomy, not a
charging theorem. -/
theorem distance_guard_dichotomy_late_entry {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u t : V} (hsu : Reachable T.G s u) (hut : Reachable T.G u t) :
    T.distance H s t ≤ T.distance H s u+T.distance H u t ∨
    ∃ z, T.LateEntry s z t ∧
      ¬ Reachable T.G u z ∧ T.distance H s t+1 ≤ T.distance H s z+T.distance H u t := by
  classical
  obtain ⟨q,hq,hqc⟩ := T.distance_spec H hut
  by_cases hqs : Allowed (T.graph H s) q
  · obtain ⟨p,hp,hpc⟩ := T.distance_spec H hsu
    have hd := T.distance_le_walk H (reachable_trans hsu hut) (p.append q)
      ((allowed_append _ _ _).mpr ⟨hp,hqs⟩)
    have hc := T.count_append_le p q
    rw [hpc,hqc] at hc
    exact Or.inl (hd.trans hc)
  · right
    simpa only [hqc] using T.incompatible_guard_late_entry hH hsu q hq hqs

theorem distance_guard_dichotomy {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s u t : V} (hsu : Reachable T.G s u) (hut : Reachable T.G u t) :
    T.distance H s t ≤ T.distance H s u+T.distance H u t ∨
    ∃ z, (s,z) ∈ T.important ∧ Reachable T.G s z ∧ Reachable T.G z t ∧
      ¬ Reachable T.G u z ∧ T.distance H s t+1 ≤ T.distance H s z+T.distance H u t := by
  rcases T.distance_guard_dichotomy_late_entry hH hsu hut with h | ⟨z,hz,hn,hgap⟩
  · exact Or.inl h
  · exact Or.inr ⟨z,hz.1,(T.important_spec hz.1).1,T.lateEntry_reachable hz,hn,hgap⟩

end GreedyShortcuts.ChainDistance.Context
