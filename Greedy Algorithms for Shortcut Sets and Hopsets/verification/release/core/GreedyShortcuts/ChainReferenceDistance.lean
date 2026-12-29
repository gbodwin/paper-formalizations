import GreedyShortcuts.ChainFixedReference
import GreedyShortcuts.ChainEntries
import Mathlib.Data.List.NodupEquivFin

/-! The modified objective restricts each demand to its frozen reference.
Support inclusion represents subsequence inclusion on legal DAG paths. -/
namespace GreedyShortcuts.ChainFixedReference

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainFirst NormalizedReachability ShortcutWalk
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I) (P : Priorities T)

private theorem rank_allowed {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t a : V} {p : DWalk s t} (hp : Allowed (T.graph H a) p) :
    Allowed (fun u v => Reachable T.G u v) p :=
  allowed_mono (fun u v h => (reachable_augment_iff T.G _ (T.augmentation_legal hH) u v).mp
    (reachable_edge h.1)) hp

/-- On a simple reference, original reachability forces the order of two
reference vertices. -/
private theorem index_le {s t : V} {p : DWalk s t} (hp : Allowed (T.graph ∅ s) p)
    {i j : ℕ} (hi : i ≤ p.length) (_hj : j ≤ p.length)
    (hr : Reachable T.G (p.getVert i) (p.getVert j)) : i ≤ j := by
  by_contra hji
  have hji' : j < i := by omega
  have hback := reachable_segment (rank_allowed T (empty_subset _) hp) hji'.le
  obtain ⟨q,hq⟩ := hback
  have he := (acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hr
    (reachable_of_lift (fun _ _ h => h) q hq)
  exact vertices_ne (ChainDistance.Context.allowed_isPath (T.graph_acyclic (empty_subset _) s) p hp)
    hji' hi he.symm

theorem reachable_filter_walk {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t a : V} {p : DWalk s t} (hp : Allowed (T.graph H a) p) : Reachable T.G s t :=
  reachable_of_lift (fun _ _ h => h) p (rank_allowed T hH hp)

private theorem reached_from_start {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t a v : V} {p : DWalk s t} (hp : Allowed (T.graph H a) p) (hv : v ∈ p.support) :
    Reachable T.G s v :=
  reachable_filter_walk T hH (allowed_subwalk hp (p.isSubwalk_takeUntil hv))

private theorem reaches_end {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t a v : V} {p : DWalk s t} (hp : Allowed (T.graph H a) p) (hv : v ∈ p.support) :
    Reachable T.G v t :=
  reachable_filter_walk T hH (allowed_subwalk hp (p.isSubwalk_dropUntil hv))

/-- Every compatible competitor lies in the closed interval of its endpoints
on the enclosing reference. -/
private theorem support_interval {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} {p : DWalk s t} (hp : Allowed (T.graph ∅ s) p)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    {a : V} {q : DWalk (p.getVert i) (p.getVert j)} (hq : Allowed (T.graph H a) q)
    (hsub : q.support ⊆ p.support) :
    q.support ⊆ (segment p i j hij).support := by
  intro v hv
  obtain ⟨k,he,hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hsub hv)
  subst v
  exact mem_segment p hij (index_le T hp (hij.trans hj) hk (reached_from_start T hH hq hv))
    (index_le T hp hk hj (reaches_end T hH hq hv))

/-- Selectors agree on subsequent reference blocks, except the starting block
which is truncated at the new source. -/
private theorem first_agrees {s t x v : V} {p : DWalk s t}
    (hp : Allowed (T.graph ∅ s) p) (hx : x ∈ p.support) (hv : v ∈ p.support)
    (hxv : Reachable T.G x v) {c : I} (hc : label T.chains v = some c)
    (hne : label T.chains x ≠ some c) :
    first T.chains x v = first T.chains s v := by
  have hfirst := first_spec T.chains T.disjoint s v
    (reached_from_start T (empty_subset _) hp hv) (by simp [hc])
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨k,hk,hkl⟩ := Walk.mem_support_iff_exists_getVert.mp
    (T.first_mem_support (empty_subset _) p hp hv hc)
  have hij := index_le T hp hil hjl (by simpa only [hi,hj] using hxv)
  have hki : i ≤ k := by
    by_contra h
    exact hne (by simpa only [hi] using (T.graph_convex (empty_subset _) hp
      (show k ≤ i by omega) hij hjl c (by rw [hk,hfirst.2.2,hc]) (by rw [hj,hc])))
  have hreach := reachable_filter_walk T (empty_subset _)
    (allowed_subwalk hp (segment_isSubwalk p i k hki))
  rw [hi,hk] at hreach
  have hh := T.first_inherits (reached_from_start T (empty_subset _) hp hx) hreach
    (by rw [hfirst.2.2,hc]; simp)
    ((first_constant T.chains s _ _ hfirst.2.2).trans rfl)
  exact (first_constant T.chains x v _ hfirst.2.2.symm).trans hh

/-- A path starting on a reference can be spliced into it if its vertices stay
on that reference and it obeys its own source's entry rule. -/
theorem allowed_on_reference {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t x y : V} {r : DWalk s t} (hr : Allowed (T.graph ∅ s) r)
    (hx : x ∈ r.support) {q : DWalk x y} (hq : Allowed (T.graph H x) q)
    (hsub : q.support ⊆ r.support) : Allowed (T.graph H s) q := by
  intro d hd
  refine ⟨(hq d hd).1,?_⟩
  rcases (hq d hd).2 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases hn : label T.chains d.snd = none
  · exact Or.inr (Or.inl hn)
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hn
  by_cases hxc : label T.chains x = some c
  · have he : first T.chains x d.snd = x :=
      (first_constant T.chains x _ _ (hc.trans hxc.symm)).trans (T.first_self x)
    have heq : d.snd = x := h.symm.trans he
    have hback := reached_from_start T hH hq (q.dart_fst_mem_support_of_mem_darts hd)
    have hf := rank_allowed T hH hq d hd
    rw [heq] at hf
    exact (d.adj.ne ((acyclic_iff_reachable_antisymm T.G).mp T.acyclic _ _ hf hback |>.trans heq.symm)).elim
  · have hv := q.dart_snd_mem_support_of_mem_darts hd
    exact Or.inr (Or.inr ((first_agrees T hr hx (hsub hv)
      (reached_from_start T hH hq hv) hc hxc).symm.trans h))

def Admissible (H : Finset (V × V)) {s t : V} (p : DWalk s t) : Prop :=
  Allowed (T.graph H s) p ∧
    ∃ hr : Reachable T.G s t, p.support ⊆ (reference T P s t hr).support

/-- Support inclusion is equivalent to the literal subsequence condition
because the DAG fixes the order of every pair of common vertices. -/
theorem admissible_iff_sublist {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} {q : DWalk s t} :
    Admissible T P H q ↔ Allowed (T.graph H s) q ∧
      ∃ hr : Reachable T.G s t, q.support.Sublist (reference T P s t hr).support := by
  classical
  refine ⟨?_,fun ⟨hq,hr,hsub⟩ => ⟨hq,hr,hsub.subset⟩⟩
  rintro ⟨hq,hr,hsub⟩
  let r := reference T P s t hr
  change q.support ⊆ r.support at hsub
  have hrv : Allowed (T.graph ∅ s) r := reference_valid T P s t hr
  have hqpath := ChainDistance.Context.allowed_isPath (T.graph_acyclic hH s) q hq
  have hpos : ∀ i : Fin q.support.length, ∃ j : Fin r.support.length,
      q.getVert i.val = r.getVert j.val := by
    intro i
    obtain ⟨j,he,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (hsub (q.getVert_mem_support i.val))
    exact ⟨⟨j,by rw [Walk.length_support]; omega⟩,he.symm⟩
  choose f hf using hpos
  have hqbound (i : Fin q.support.length) : i.val ≤ q.length :=
    Nat.le_of_lt_succ (i.isLt.trans_eq (Walk.length_support q))
  have hrbound (i : Fin r.support.length) : i.val ≤ r.length :=
    Nat.le_of_lt_succ (i.isLt.trans_eq (Walk.length_support r))
  have hmono : StrictMono f := by
    intro i j hij
    have hle : i.val ≤ j.val := Nat.le_of_lt hij
    obtain ⟨d,hd⟩ := reachable_segment (rank_allowed T hH hq) hle
    have hreach := reachable_of_lift (fun _ _ h => h) d hd
    have hrr : Reachable T.G (r.getVert (f i).val) (r.getVert (f j).val) := by
      rw [← hf i,← hf j]
      exact hreach
    have hfij := index_le T hrv (hrbound (f i)) (hrbound (f j)) hrr
    apply lt_of_le_of_ne hfij
    intro he
    have heq : q.getVert i.val = q.getVert j.val := (hf i).trans (he ▸ (hf j).symm)
    exact vertices_ne hqpath (show i.val < j.val from hij) (hqbound j) heq
  refine ⟨hq,hr,List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    ⟨OrderEmbedding.ofStrictMono f hmono,?_⟩⟩
  intro i
  change q.support[i.val] = r.support[(f i).val]
  rw [← q.getVert_eq_support_getElem (hqbound i),← r.getVert_eq_support_getElem (hrbound (f i))]
  exact hf i

theorem admissible_reference (H : Finset (V × V)) {s t : V} (hr : Reachable T.G s t) :
    Admissible T P H (reference T P s t hr) :=
  ⟨allowed_mono (T.graph_mono (empty_subset _) s) (reference_valid T P s t hr),hr,
    fun _ hv => hv⟩

theorem admissible_mono {H J : Finset (V × V)} (hHJ : H ⊆ J)
    {s t : V} {p : DWalk s t} (hp : Admissible T P H p) : Admissible T P J p :=
  ⟨allowed_mono (T.graph_mono hHJ s) hp.1,hp.2⟩

theorem admissible_subwalk {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t x y : V} {p : DWalk s t} {q : DWalk x y}
    (hp : Admissible T P H p) (hq : q.IsSubwalk p) : Admissible T P H q := by
  obtain ⟨hr,hsub⟩ := hp.2
  have hallow := T.subwalk_valid hH hp.1 hq
  have hreach := reachable_filter_walk T hH hallow
  have hs : q.support ⊆ (reference T P s t hr).support :=
    fun _ hv => hsub ((Walk.isSubwalk_iff_support_isInfix.mp hq).subset hv)
  let r := reference T P s t hr
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp (hs q.start_mem_support)
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp (hs q.end_mem_support)
  have hij := index_le T (reference_valid T P s t hr) hil hjl
    (by simpa only [hi,hj] using hreach)
  let q' := q.copy hi.symm hj.symm
  have hq' : Allowed (T.graph H x) q' := by simpa [Allowed,q'] using hallow
  have hqsub : q'.support ⊆ (segment r i j hij).support :=
    support_interval T hH (reference_valid T P s t hr) hij hjl hq'
      (by simpa [q',r] using hs)
  let seg := (segment r i j hij).copy hi hj
  have hseg : seg.IsSubwalk r := (segment_isSubwalk r i j hij).copy hi hj rfl rfl
  refine ⟨hallow,hreach,?_⟩
  rw [← reference_consistent T P hr hreach hseg]
  simpa [seg,q'] using hqsub

theorem admissible_splice {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t x y : V} (l : DWalk s x) (p q : DWalk x y) (r : DWalk y t)
    (hp : Admissible T P H ((l.append p).append r)) (hq : Admissible T P H q) :
    Admissible T P H ((l.append q).append r) := by
  obtain ⟨hr,hsub⟩ := hp.2
  obtain ⟨hxy,hqsub⟩ := hq.2
  have hpsub : p.IsSubwalk ((l.append p).append r) := ⟨l,r,rfl⟩
  let ref := reference T P s t hr
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp
    (hsub ((Walk.isSubwalk_iff_support_isInfix.mp hpsub).subset p.start_mem_support))
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp
    (hsub ((Walk.isSubwalk_iff_support_isInfix.mp hpsub).subset p.end_mem_support))
  have hij := index_le T (reference_valid T P s t hr) hil hjl
    (by simpa only [hi,hj] using hxy)
  let seg := (segment ref i j hij).copy hi hj
  have hseg : seg.IsSubwalk ref := (segment_isSubwalk ref i j hij).copy hi hj rfl rfl
  have hsubq : q.support ⊆ ref.support := by
    rw [← reference_consistent T P hr hxy hseg] at hqsub
    exact fun _ hv => (Walk.isSubwalk_iff_support_isInfix.mp hseg).subset (hqsub hv)
  have hparts := (allowed_append _ _ _).mp hp.1
  have hl := ((allowed_append _ _ _).mp hparts.1).1
  have hx := hsub ((Walk.isSubwalk_iff_support_isInfix.mp hpsub).subset p.start_mem_support)
  refine ⟨(allowed_append _ _ _).mpr ⟨(allowed_append _ _ _).mpr
    ⟨hl,allowed_on_reference T hH (reference_valid T P s t hr) hx hq.1 hsubq⟩,hparts.2⟩,hr,?_⟩
  intro v hv
  simp only [Walk.mem_support_append_iff] at hv
  rcases hv with (hv | hv) | hv
  · exact hsub (by simp [Walk.mem_support_append_iff,hv])
  · exact hsubq hv
  · exact hsub (by simp [Walk.mem_support_append_iff,hv])

private theorem exists_count (H : Finset (V × V)) {s t : V} (hr : Reachable T.G s t) :
    ∃ n, ∃ p : DWalk s t, Admissible T P H p ∧ T.count p = n :=
  ⟨_,_,admissible_reference T P H hr,rfl⟩

/-- For reachable pairs the value is an attained minimum. The conventional
value for unreachable pairs is never used in the important-pair sum. -/
noncomputable def delta (H : Finset (V × V)) (s t : V) : ℕ := by
  classical
  exact if hr : Reachable T.G s t then Nat.find (exists_count T P H hr) else 0

theorem delta_spec (H : Finset (V × V)) {s t : V} (hr : Reachable T.G s t) :
    ∃ p : DWalk s t, Admissible T P H p ∧ T.count p = delta T P H s t := by
  classical
  simpa only [delta,dite_eq_left hr] using Nat.find_spec (exists_count T P H hr)

theorem delta_le_count {H : Finset (V × V)} {s t : V} {p : DWalk s t}
    (hp : Admissible T P H p) : delta T P H s t ≤ T.count p := by
  classical
  obtain ⟨hr,_⟩ := hp.2
  simp only [delta,dite_eq_left hr]
  exact Nat.find_min' (exists_count T P H hr) ⟨p,hp,rfl⟩

theorem delta_antitone (s t : V) : Antitone (fun H => delta T P H s t) := by
  classical
  intro H J hHJ
  by_cases hr : Reachable T.G s t
  · obtain ⟨p,hp,he⟩ := delta_spec T P H hr
    exact (delta_le_count T P (admissible_mono T P hHJ hp)).trans_eq he
  · simp [delta,hr]

theorem splice_count {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t x y : V} (l : DWalk s x) (p q : DWalk x y) (r : DWalk y t)
    (hp : Admissible T P H ((l.append p).append r)) (hq : Admissible T P H q) :
    T.count ((l.append q).append r) + T.count p =
      T.count ((l.append p).append r) + T.count q := by
  have hnew := (admissible_splice T P hH l p q r hp hq).1
  have hc₁ := T.count_append_exact hH _ r hp.1
  have hc₂ := T.count_append_exact hH _ r hnew
  have hl₁ := T.count_append_exact hH l p ((allowed_append _ _ _).mp hp.1).1
  have hl₂ := T.count_append_exact hH l q ((allowed_append _ _ _).mp hnew).1
  omega

theorem delta_subwalk_min {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t x y : V} {p : DWalk s t} {q : DWalk x y}
    (hp : Admissible T P H p) (hmin : T.count p = delta T P H s t)
    (hq : q.IsSubwalk p) : T.count q = delta T P H x y := by
  have hvalid := admissible_subwalk T P hH hp hq
  have hle := delta_le_count T P hvalid
  obtain ⟨hr,_⟩ := hvalid.2
  obtain ⟨w,hw,hcost⟩ := delta_spec T P H hr
  obtain ⟨l,r,rfl⟩ := hq
  have hsp := admissible_splice T P hH l q w r hp hw
  have hcomp := delta_le_count T P hsp
  have hsplit := splice_count T P hH l q w r hp hw
  omega

/-- Forgetting the reference constraint gives an admissible competitor for the
historical normalized distance, allowing reuse of the hopbound conversion. -/
theorem unrestricted_le_delta {H : Finset (V × V)} {s t : V}
    (hr : Reachable T.G s t) : T.distance H s t ≤ delta T P H s t := by
  obtain ⟨p,hp,he⟩ := delta_spec T P H hr
  exact (T.distance_le_walk H hr p hp.1).trans_eq he

end GreedyShortcuts.ChainFixedReference
