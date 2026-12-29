import GreedyShortcuts.ChainCover
import GreedyShortcuts.ChainEndpointFloor
import GreedyShortcuts.ChainGreedy
import GreedyShortcuts.ChainPaperValidity
import GreedyShortcuts.ChainTransitionCost

/-! An active, empty-shortcut-state counterexample to the subpath assertion
in the proof of Lemma 5.7. Both the longest distance and the two local
distances refer to the unrestricted normalized objective. -/
namespace GreedyShortcuts.ChainSubpathCounterexample

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainUnion ChainFirst ChainCover
open ChainTransitionCost FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking

private def edges : Finset (Fin 8 × Fin 8) :=
  {(0,1),(1,2),(2,3),(3,7),(0,4),(4,5),(5,6),(6,7),(1,6)}

private def G (u v : Fin 8) : Prop := (u,v) ∈ edges

local instance (u v : Fin 8) : Decidable (G u v) := inferInstanceAs (Decidable ((u,v) ∈ edges))

private theorem walk_preserves (A : Fin 8 → Prop) (hA : ∀ u v, G u v → A u → A v)
    {s t : Fin 8} (p : DWalk s t) (hp : Allowed G p) (hs : A s) : A t := by
  induction p with
  | nil => exact hs
  | @cons s u t ha p ih =>
    obtain ⟨he,hp⟩ := (allowed_cons _ ha p).mp hp
    exact ih hp (hA s u he hs)

private theorem forward : ∀ u v : Fin 8, G u v → u ≤ v := by decide

private theorem acyclic : Acyclic G := by
  apply (acyclic_iff_reachable_antisymm _).mpr
  rintro s t ⟨p,hp⟩ ⟨q,hq⟩
  exact le_antisymm
    (walk_preserves (s ≤ ·) (fun u v h hu => hu.trans (forward u v h)) p hp le_rfl)
    (walk_preserves (t ≤ ·) (fun u v h hu => hu.trans (forward u v h)) q hq le_rfl)

private def vertices (c : Fin 6) : List (Fin 8) :=
  ([[0,1],[2],[3],[4],[5,6],[7]] : List (List (Fin 8)))[c.val]

private def color (v : Fin 8) : Fin 6 :=
  ([0,0,1,2,3,4,4,5] : List (Fin 6))[v.val]

private theorem vertices_nodup : ∀ c, (vertices c).Nodup := by decide

private theorem chain_edge : ∀ (c : Fin 6) (i j : Fin (vertices c).length),
    i < j → G ((vertices c).get i) ((vertices c).get j) := by decide

private def chain (c : Fin 6) : Chain G where
  length := (vertices c).length
  node := (vertices c).get
  injective := (vertices_nodup c).injective_get
  forward i j hij := reachable_edge (chain_edge c i j hij)

private theorem disjoint : Pairwise (fun i j => Disjoint (chain i).support (chain j).support) := by
  change ∀ i j : Fin 6, i ≠ j → Disjoint (chain i).support (chain j).support
  decide

private theorem chain_length : ∀ c : Fin 6, (chain c).length ≤ 2 := by decide

private noncomputable def T : ChainDistance.Context (Fin 8) (Fin 6) where
  G := G
  acyclic := acyclic
  chains := chain
  disjoint := disjoint
  K := 2
  witnesses c := Classical.choice (pathWitness_nonempty _ _ (chain_length c))

private theorem color_mem : ∀ v, v ∈ (chain (color v)).support := by decide

private theorem label_eq (v : Fin 8) : label T.chains v = some (color v) :=
  label_of_mem T.chains T.disjoint (color_mem v)

private theorem cover : IsCover T 0 := by
  intro s t p _ _
  simp [uncovered, label_eq]

private theorem base_edge {u v : Fin 8} (h : (u,v) ∈ T.base) : G u v := by
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
  obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact chain_edge c i j ((T.witnesses c).forward _ hij)

private theorem filtered_edge {s u v : Fin 8} (h : T.graph ∅ s u v) : G u v := by
  rcases h.1 with he | he
  · exact he
  · exact base_edge (by simpa only [union_empty] using he)

private theorem entry_at_min {s : Fin 8} {c : Fin 6} (i : Fin (T.chains c).length)
    (hi : Reachable G s ((T.chains c).node i))
    (hmin : ∀ j, Reachable G s ((T.chains c).node j) → i ≤ j) :
    entry T.chains s c = (T.chains c).node i := by
  classical
  have his : i ∈ reachableIndices T.chains s c := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hn : (reachableIndices T.chains s c).Nonempty := ⟨_,his⟩
  simp only [entry,dite_eq_left hn]
  congr 1
  exact le_antisymm (min'_le _ _ his) (hmin _ (mem_filter.mp (min'_mem _ hn)).2)

private theorem singleton_eq : ∀ a b : Fin 8,
    color a = color b → (vertices (color b)).length = 1 → a = b := by decide

private theorem singleton_first {s v : Fin 8} (hv : (vertices (color v)).length = 1)
    (hr : Reachable G s v) : first T.chains s v = v := by
  have h := (first_spec T.chains T.disjoint s v hr (by simp [label_eq])).2.2
  simp only [label_eq,Option.some.injEq] at h
  exact singleton_eq _ _ h hv

private def cut : Finset (Fin 8) := {1,2,3,6,7}

private theorem cut_closed : ∀ u v : Fin 8, G u v → u ∈ cut → v ∈ cut := by decide

private theorem not_reaches_15 : ¬ Reachable G 1 5 := by
  rintro ⟨p,hp⟩
  exact (by decide : (5 : Fin 8) ∉ cut) (walk_preserves (· ∈ cut) cut_closed p hp (by decide))

private theorem earliest_06 : first T.chains 0 6 = 5 := by
  have h05 : Reachable G 0 5 :=
    reachable_trans (reachable_edge (by decide : G 0 4)) (reachable_edge (by decide : G 4 5))
  simp only [first,label_eq]
  exact entry_at_min (c := 4) ⟨0,by decide⟩ h05 (fun j _ => Nat.zero_le j.val)

private theorem earliest_16 : first T.chains 1 6 = 6 := by
  have h16 : Reachable G 1 6 := reachable_edge (by decide : G 1 6)
  simp only [first,label_eq]
  apply entry_at_min (c := 4) ⟨1,by decide⟩ h16
  intro j hj
  by_contra hn
  have hj0 : j = ⟨0,by decide⟩ := Fin.ext (by
    change ¬ (1 : ℕ) ≤ j.val at hn
    change j.val = 0
    omega)
  subst j
  exact not_reaches_15 hj

private theorem invalid_16_from_0 : ¬ T.graph ∅ 0 1 6 := by
  intro h
  have hc := h.2
  simp only [label_eq, earliest_06] at hc
  exact (by decide : ¬ (some (color 1) = some (color 6) ∨ some (color 6) = none ∨ (5 : Fin 8) = 6)) hc

private def cost : Fin 8 → Fin 8 → ℕ := charge (fun x => some (color x))

private theorem count_eq {s t : Fin 8} (p : DWalk s t) (hp : Allowed (T.graph ∅ s) p) :
    T.count p = 1 + walkCost cost p := by
  have hl : label T.chains = (fun v => some (color v)) := funext label_eq
  simpa only [hl,cost,present] using count_eq_entry_cost T (empty_subset _) p hp

private def level (v : Fin 8) : ℕ := ([1,1,2,3,2,3,3,4] : List ℕ)[v.val]
private def levelOne (v : Fin 8) : ℕ := ([1,1,2,2,2,2,2,3] : List ℕ)[v.val]

private theorem level_range : ∀ v : Fin 8, 1 ≤ level v ∧ level v ≤ 4 := by decide

private theorem level_upper : ∀ u v, G u v → level u + cost u v ≤ level v := by decide

private theorem level_lower : ∀ u v, G u v → (u,v) ≠ (1,6) →
    level v ≤ level u + cost u v := by decide

private theorem levelOne_lower : ∀ u v, G u v → levelOne v ≤ levelOne u + cost u v := by decide

private theorem all_walks_upper {s t : Fin 8} (p : DWalk s t) (hp : Allowed G p) :
    level s + walkCost cost p ≤ level t := by
  induction p with
  | nil => simp
  | @cons s u t ha p ih =>
    obtain ⟨he,hp⟩ := (allowed_cons _ ha p).mp hp
    have hl := level_upper s u he
    have hu := ih hp
    rw [walkCost_cons]
    omega

private theorem lower_of_local {s t : Fin 8} (hr : Reachable G s t)
    (d : Fin 8 → ℕ) (hs : d s = 1)
    (hd : ∀ u v, T.graph ∅ s u v → d v ≤ d u + cost u v) :
    d t ≤ T.distance ∅ s t := by
  obtain ⟨p,hp,he⟩ := T.distance_spec ∅ hr
  have hwalk {u v : Fin 8} (q : DWalk u v) (hq : Allowed (T.graph ∅ s) q) :
      d v ≤ d u + walkCost cost q := by
    induction q with
    | nil => simp
    | @cons u a v ha q ih =>
      obtain ⟨harc,hq⟩ := (allowed_cons _ ha q).mp hq
      have h1 := hd u a harc
      have h2 := ih hq
      rw [walkCost_cons]
      omega
  rw [← he, count_eq p hp, ← hs]
  exact hwalk p hp

private theorem all_distances_upper {s t : Fin 8} (hr : Reachable G s t) : T.distance ∅ s t ≤ 4 := by
  obtain ⟨p,hp,hc⟩ := T.distance_spec ∅ hr
  have h := all_walks_upper p (allowed_mono (fun _ _ => filtered_edge) hp)
  have hs := (level_range s).1
  have ht := (level_range t).2
  rw [← hc,count_eq p hp]
  omega

private def cons (s u : Fin 8) {t : Fin 8} (h : s ≠ u) (p : DWalk u t) : DWalk s t :=
  .cons (by simpa using h) p

private def sub : DWalk (1 : Fin 8) 7 :=
  cons 1 2 (by decide) (cons 2 3 (by decide) (cons 3 7 (by decide) .nil))

private def initialArc : DWalk (0 : Fin 8) 1 := cons 0 1 (by decide) .nil

private def long : DWalk (0 : Fin 8) 7 := initialArc.append sub

private def bypass : DWalk (1 : Fin 8) 7 :=
  cons 1 6 (by decide) (cons 6 7 (by decide) .nil)

private theorem reach_step {s u v : Fin 8} (hr : Reachable G s u) (he : G u v) :
    Reachable G s v :=
  reachable_trans hr (reachable_edge he)

private theorem singleton_edge {s u v : Fin 8} (hr : Reachable G s u)
    (he : G u v) (hv : (vertices (color v)).length = 1) : T.graph ∅ s u v :=
  ⟨Or.inl he,Or.inr (Or.inr (singleton_first hv (reach_step hr he)))⟩

private theorem long_valid : Allowed (T.graph ∅ 0) long := by
  have h01 : G 0 1 := by decide
  have h12 : G 1 2 := by decide
  have h23 : G 2 3 := by decide
  have h37 : G 3 7 := by decide
  have hr01 := reachable_edge h01
  have hr02 := reach_step hr01 h12
  have hr03 := reach_step hr02 h23
  simp only [long,initialArc,cons,Walk.cons_append,Walk.nil_append,sub,allowed_cons,allowed_nil,and_true]
  exact ⟨⟨Or.inl h01,Or.inl (by rw [label_eq,label_eq]; decide)⟩,
    singleton_edge hr01 h12 (by decide),singleton_edge hr02 h23 (by decide),
    singleton_edge hr03 h37 (by decide)⟩

private theorem bypass_valid : Allowed (T.graph ∅ 1) bypass := by
  have h16 : G 1 6 := by decide
  have h67 : G 6 7 := by decide
  simp only [bypass,cons,allowed_cons,allowed_nil,and_true]
  exact ⟨⟨Or.inl h16,Or.inr (Or.inr earliest_16)⟩,singleton_edge (reachable_edge h16) h67 (by decide)⟩

private theorem sub_isSubwalk : sub.IsSubwalk long := by
  exact ⟨initialArc,.nil,by simp [long]⟩

private theorem splice_invalid : ¬ Allowed (T.graph ∅ 0) (initialArc.append bypass) := by
  intro hh
  have hb := ((allowed_append _ _ _).mp hh).2
  exact invalid_16_from_0 ((allowed_cons _ _ _).mp hb).1

private theorem important_to_7 {s : Fin 8} (hr : Reachable G s 7) : (s,7) ∈ T.important := by
  classical
  let i : Fin (T.chains 5).length := ⟨0,by decide⟩
  have hm : i ∈ reachableIndices T.chains s 5 :=
    mem_filter.mpr ⟨mem_univ _,hr⟩
  refine mem_image.mpr ⟨(s,5),mem_filter.mpr ⟨mem_univ _,⟨i,hm⟩⟩,?_⟩
  exact congrArg (s, ·) (entry_at_min (c := 5) i hr (fun j _ => Nat.zero_le j.val))

/-- At n=8 the source's cover budget is eight chains and at most two
uncovered vertices per path. This witness has six chains and none uncovered.
Even an initially longest normalized minimizer can have a valid, nonminimal
subpath between important endpoints. -/
theorem active_subpath_failure :
    ∃ (C : ChainDistance.Context (Fin 8) (Fin 6)) (p : DWalk (0 : Fin 8) 7) (q : DWalk (1 : Fin 8) 7),
      IsCover C 0 ∧ (0,7) ∈ C.important ∧ (1,7) ∈ C.important ∧
      C.PaperValid ∅ p ∧ C.count p = 4 ∧ C.distance ∅ 0 7 = 4 ∧
      (∀ d ∈ C.important, C.distance ∅ d.1 d.2 ≤ 4) ∧ q.IsSubwalk p ∧
      C.PaperValid ∅ q ∧ C.count q = 4 ∧ C.distance ∅ 1 7 = 3 ∧
      ∃ (l : DWalk (0 : Fin 8) 1) (r : DWalk (1 : Fin 8) 7), l.append q = p ∧
        C.PaperValid ∅ r ∧ C.count r = 3 ∧ ¬ C.PaperValid ∅ (l.append r) := by
  have hr07 : Reachable G 0 7 := ⟨long,allowed_mono (fun _ _ => filtered_edge) long_valid⟩
  have hr17 : Reachable G 1 7 := ⟨bypass,allowed_mono (fun _ _ => filtered_edge) bypass_valid⟩
  have hsub := T.subwalk_valid (empty_subset _) long_valid sub_isSubwalk
  have hlong : T.count long = 4 := (count_eq long long_valid).trans (by decide)
  have hshort : T.count bypass = 3 := (count_eq bypass bypass_valid).trans (by decide)
  have h07 := lower_of_local hr07 level (by decide) (fun u v h =>
    level_lower u v (filtered_edge h) (by
      intro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact invalid_16_from_0 h))
  have h17 := lower_of_local hr17 levelOne (by decide) (fun u v h => levelOne_lower u v (filtered_edge h))
  have hvalid {s t : Fin 8} (p : DWalk s t) := T.paperValid_iff_allowed (empty_subset _) p
  refine ⟨T,long,sub,cover,important_to_7 hr07,important_to_7 hr17,(hvalid _).mpr long_valid,hlong,
    ?_,(fun d hd => all_distances_upper (T.important_spec hd).1),sub_isSubwalk,(hvalid _).mpr hsub,
    (count_eq sub hsub).trans (by decide),?_,⟨initialArc,bypass,rfl,(hvalid _).mpr bypass_valid,hshort,?_⟩⟩
  · exact le_antisymm ((T.distance_le_walk ∅ hr07 long long_valid).trans_eq hlong) h07
  · exact le_antisymm ((T.distance_le_walk ∅ hr17 bypass bypass_valid).trans_eq hshort) h17
  · exact fun h => splice_invalid ((hvalid _).mp h)

/-- At the actual unrestricted greedy output the maximum is two, and no
augmentation at all can halve it. The literal lemma needs its active cutoff. -/
theorem cutoff_halving_failure :
    ∃ C : ChainDistance.Context (Fin 8) (Fin 6), IsCover C 0 ∧
      let H := C.output 2 (by decide)
      H ⊆ candidates C.G ∧ (0,7) ∈ C.important ∧ C.stopped 2 H ∧ C.distance H 0 7 = 2 ∧
        ∀ J, ¬ C.stopped 1 J := by
  have hr : Reachable G 0 7 := ⟨long,allowed_mono (fun _ _ => filtered_edge) long_valid⟩
  have hm := important_to_7 hr
  have hfloor : ∀ J, 2 ≤ T.distance J 0 7 := by
    intro J
    have h := T.endpointFloor_le_distance J hr
    rwa [T.endpointFloor_eq_two (label_eq 0) (label_eq 7) (by decide)] at h
  have hstop := T.output_stopped 2 (by decide)
  refine ⟨T,cover,T.output_legal 2 (by decide),hm,hstop,le_antisymm (hstop (0,7) hm) (hfloor _),?_⟩
  intro J hj
  have h1 := hj (0,7) hm
  exact (by decide : ¬ 2 ≤ 1) ((hfloor J).trans h1)

end GreedyShortcuts.ChainSubpathCounterexample
