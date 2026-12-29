import GreedyShortcuts.ChainCover
import GreedyShortcuts.ChainEndpointFloor
import GreedyShortcuts.ChainHopCorrectness
import GreedyShortcuts.ChainValidity

/-! A printed-scale active state with `L = 3` cannot reach `L/2`.
The meaningful active-phase target must respect the endpoint floor. -/
namespace GreedyShortcuts.ChainActiveHalvingCutoff

open Finset SimpleGraph DirectedPaths CanonicalSegments ChainUnion ChainFirst ChainCover
open LinearDistancePreservers.ConsistentTiebreaking

private def G (u v : Fin 8) : Prop := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

local instance (u v : Fin 8) : Decidable (G u v) := inferInstanceAs
  (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))

private theorem rank_walk (rank : Fin 8 → ℕ) (hStep : ∀ u v, G u v → rank u+1 = rank v)
    {s t : Fin 8} (p : DWalk s t) (hp : Allowed G p) : rank s+p.length = rank t := by
  induction p with
  | nil => rfl
  | @cons s u t e p ih =>
    obtain ⟨he,hq⟩ := (allowed_cons _ e p).mp hp
    have h := hStep s u he
    have hDone := ih hq
    rw [Walk.length_cons]
    omega

private theorem value_step : ∀ u v : Fin 8, G u v → u.val+1 = v.val := by decide

private theorem acyclic : Acyclic G := by
  apply (acyclic_iff_reachable_antisymm _).mpr
  rintro s t ⟨p,hp⟩ ⟨q,hq⟩
  have h₁ := rank_walk Fin.val value_step p hp
  have h₂ := rank_walk Fin.val value_step q hq
  exact Fin.ext (by omega)

private def single (v : Fin 8) : Chain G where
  length := 1
  node := fun _ => v
  injective := fun i j _ => Subsingleton.elim i j
  forward i j hij := by omega

private theorem single_support (v : Fin 8) : (single v).support = {v} := by
  ext a
  constructor
  · intro h
    obtain ⟨_,_,he⟩ := mem_image.mp h
    exact mem_singleton.mpr he.symm
  · intro h
    exact mem_image.mpr ⟨(0 : Fin 1),mem_univ _,(mem_singleton.mp h).symm⟩

private noncomputable def T : ChainDistance.Context (Fin 8) (Fin 8) where
  G := G
  acyclic := acyclic
  chains := single
  disjoint := fun i j hij => by simp [single_support,hij]
  K := 1
  witnesses c := Classical.choice (pathWitness_nonempty _ _ (by rfl : (single c).length ≤ 1))

private theorem label_eq (v : Fin 8) : label T.chains v = some v :=
  label_of_mem T.chains T.disjoint (by simp [T,single_support])

private theorem no_base {u v : Fin 8} (h : (u,v) ∈ T.base) : False := by
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
  obtain ⟨⟨i,j⟩,hij,_⟩ := mem_image.mp hc
  have lt := (T.witnesses c).forward _ hij
  change i < j at lt
  have hEq : i = j := Subsingleton.elim (α := Fin 1) i j
  exact (lt_irrefl _ (hEq ▸ lt))

private theorem old_edge {s u v : Fin 8} (h : T.graph ∅ s u v) : G u v := by
  rcases h.1 with he | he
  · exact he
  · exact (no_base (by simpa only [union_empty] using he)).elim

private def rank (v : Fin 8) : ℕ := min v.val 2

private theorem rank_step : ∀ u v : Fin 8, G u v → rank u+1 = rank v := by decide

private theorem original_count {s t : Fin 8} (p : DWalk s t) (hp : Allowed G p) :
    T.count p = p.length+1 := by
  classical
  have hSet : T.chainSet p = p.support.toFinset := by
    ext v
    simp [ChainDistance.Context.chainSet,label_eq]
  rw [ChainDistance.Context.count,hSet,
    List.toFinset_card_of_nodup (ChainDistance.Context.allowed_isPath acyclic p hp).support_nodup,
    Walk.length_support]

private theorem important_on_reach {s t : Fin 8} (h : Reachable G s t) : (s,t) ∈ T.important := by
  have hf : label T.chains t ≠ none := by simp [label_eq]
  have he := (first_spec T.chains T.disjoint s t h hf).2.2
  have hFirst : first T.chains s t = t := by simpa only [label_eq,Option.some.injEq] using he
  rw [← hFirst]
  exact T.first_important h (label_eq t)

/-- The cutoff is two and the initial maximum is three. The active
instance cannot attain the literal halving target under any augmentation. -/
theorem active_floor_blocks_literal_half :
    ∃ C : ChainDistance.Context (Fin 8) (Fin 8), IsCover C 0 ∧ C.stopped 3 ∅ ∧
      (0,2) ∈ C.important ∧ C.distance ∅ 0 2 = 3 ∧ ¬ C.stopped 2 ∅ ∧
      ∀ H, ¬ C.stopped (3/2) H := by
  have hr : Reachable G 0 2 :=
    reachable_trans (reachable_edge (by decide : G 0 1)) (reachable_edge (by decide : G 1 2))
  have hi := important_on_reach hr
  have hCover : IsCover T 0 := by
    intro _ _ p _ _
    simp [uncovered,label_eq]
  have hBound : T.stopped 3 ∅ := by
    rintro ⟨s,t⟩ hst
    obtain ⟨p,hp,hpMin⟩ := T.distance_spec ∅ (T.important_spec hst).1
    have hAllowed : Allowed G p := allowed_mono (fun _ _ => old_edge) hp
    have hLength := rank_walk rank rank_step p hAllowed
    have hLast : rank t ≤ 2 := min_le_right _ _
    rw [← hpMin,original_count p hAllowed]
    omega
  obtain ⟨p,hp,hpMin⟩ := T.distance_spec ∅ hr
  have hAllowed : Allowed G p := allowed_mono (fun _ _ => old_edge) hp
  have hLength := rank_walk rank rank_step p hAllowed
  have hExact : T.distance ∅ 0 2 = 3 := by
    rw [← hpMin,original_count p hAllowed]
    change 0+p.length = 2 at hLength
    omega
  refine ⟨T,hCover,hBound,hi,hExact,?_,?_⟩
  · intro hh
    have h := hh (0,2) hi
    change T.distance ∅ 0 2 ≤ 2 at h
    omega
  · intro H hH
    have h := hH (0,2) hi
    have hFloor := T.endpointFloor_le_distance H hr
    rw [T.endpointFloor_eq_two (label_eq 0) (label_eq 2) (by decide)] at hFloor
    exact (by decide : ¬ 2 ≤ 3/2) (hFloor.trans h)

/-- The unaffected prefix and suffix of a path with one inserted chord
cannot both fit below the literal half-target. -/
theorem one_chord_leaves_long_subinterval {length tail head : ℕ}
    (hHead : head ≤ length) (hGap : tail+2 ≤ head) :
    length/2 < max (head-1) (length-tail) := by
  by_contra! h
  have hPrefix : head-1 ≤ length/2 := (le_max_left _ _).trans h
  have hSuffix : length-tail ≤ length/2 := (le_max_right _ _).trans h
  omega

end GreedyShortcuts.ChainActiveHalvingCutoff
