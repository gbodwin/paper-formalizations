import RestorableShortestPaths.CoreTheorem28
import RestorableShortestPaths.CoreOverlay

/-!
# Extracting Algorithm 1's outgoing trees

Read one parent pointer for each reached vertex. The resulting list is
proved to present exactly the overlay used by the restoration theorem.
For a source pair both orientations of each tree edge are offered. Shared
tree edges may be offered twice, avoiding a sorting or deduplication pass.
-/

namespace RestorableShortestPaths.BFS

open Replacement

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {w : Arc V → Int}
    {π : Scheme V} {ρ : Family V} {s t x y : V} {net : Network V}

theorem track_contains (hg : Generated G w π) (hn : Represents G w net) (s x : V)
    (k : Nat) : x ∈ (track net s k).levels.flatten ↔ Reach G s x ∧ (π s x).length ≤ k := by
  induction k with
  | zero =>
    change x ∈ [[s]].flatten ↔ _
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨(Walk.nil _).reach,by simp [hg.scheme.self]⟩
    · rintro ⟨hr,hl⟩
      exact (zero_length hg hr (by omega)).symm
  | succ k ih =>
    rw [track_levels,List.flatten_cons,List.mem_append,(run_invariant hg hn s (k+1)).layer,ih]
    constructor
    · rintro (⟨hr,h⟩ | ⟨hr,h⟩) <;> exact ⟨hr,by omega⟩
    · rintro ⟨hr,h⟩
      by_cases he : (π s x).length = k+1
      · exact Or.inl ⟨hr,he⟩
      · exact Or.inr ⟨hr,by omega⟩

def pointer (r : History V) (x : V) : Option (Arc V) :=
  match r.final.table x with
  | none => none
  | some b => b.back.head?

def treeArcs (r : History V) : Route V := r.levels.flatten.filterMap (pointer r)

variable [Fintype V]

theorem tree_length (hg : Generated G w π) (hn : Represents G w net) (s : V) :
    (treeArcs (track net s (Fintype.card V))).length ≤ Fintype.card V := by
  apply (List.length_filterMap_le _ _).trans
  rw [List.length_flatten]
  exact track_level_work hg hn _ _

theorem pointer_eq (hg : Generated G w π) (hn : Represents G w net) (hr : Reach G s t) :
    pointer (track net s (Fintype.card V)) t = (π s t).getLast? := by
  simp only [pointer,track_final,run_hit hg hn hr,code,List.head?_reverse]

theorem tree_mem (hg : Generated G w (ρ [])) (hn : Represents G w net) (s x y : V) :
    (x,y) ∈ treeArcs (track net s (Fintype.card V)) ↔ (x,y) ∈ overlay G ρ 0 {s} := by
  rw [treeArcs,List.mem_filterMap,mem_overlay]
  constructor
  · rintro ⟨z,hz,he⟩
    have hr := ((track_contains hg hn _ _ _).mp hz).1
    rw [pointer_eq hg hn hr,List.getLast?_eq_some_iff] at he
    obtain ⟨p,hp⟩ := he
    have hw := (hg.hit hr).shortest.walk
    rw [hp] at hw
    obtain ⟨u,_,hu⟩ := hw.split
    have heq := hu.uncons.2.2.nil_eq
    subst z
    exact ⟨s,Finset.mem_singleton_self _,[],by simp [Valid],Nat.le_refl _,hr,p,hp⟩
  · rintro ⟨z,hz,F,_,hf,hr,he⟩
    obtain rfl := Finset.mem_singleton.mp hz
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hf)
    change Reach G z y at hr
    have hl := List.Nodup.length_le_card (hg.hit hr).shortest.simple
    simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil] at hl
    refine ⟨y,(track_contains hg hn _ _ _).mpr ⟨hr,by omega⟩,?_⟩
    rw [pointer_eq hg hn hr,List.getLast?_eq_some_iff]
    exact he

def pairArcs (r q : History V) : Route V := both (treeArcs r ++ treeArcs q)

theorem pair_length (hg : Generated G w π) (hn : Represents G w net) (s t : V) :
    let n := Fintype.card V
    (pairArcs (track net s n) (track net t n)).length ≤ 4*n := by
  dsimp only
  rw [pairArcs,both_length,List.length_append]
  have := tree_length hg hn s
  have := tree_length hg hn t
  omega

theorem pair_arcs (hg : Generated G w (ρ [])) (hn : Represents G w net)
    (hr : RPTS G 1 ρ) (s t : V) :
    let n := Fintype.card V
    ArcList (graphOf (pairData G ρ 0 s t)) (pairArcs (track net s n) (track net t n)) := by
  dsimp only
  intro x y
  rw [pairArcs,both_mem]
  simp only [List.mem_append,Prod.swap_prod_mk,tree_mem hg hn]
  have h₀ : RPTS G 0 ρ := hr.lower (Nat.zero_le _)
  change (_ ∨ _) ∨ (_ ∨ _) ↔ x ≠ y ∧ (_ ∨ _)
  simp only [pairData,Finset.mem_union]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  intro he
  subst y
  rcases h with (h | h) | (h | h) <;> exact G.loopless ((mem_overlay.mp h).adj h₀)

theorem pair_ready (hr : RPTS G 1 ρ) (hc : FamilyConsistent G 1 ρ) (s t : V) :
    Ready G (graphOf (pairData G ρ 0 s t)) (ρ []) s ∧
    Ready G (graphOf (pairData G ρ 0 s t)) (ρ []) t := by
  have h₀ : RPTS G 0 ρ := hr.lower (Nat.zero_le _)
  have hc₀ : FamilyConsistent G 0 ρ := hc.lower (Nat.zero_le _)
  have hs := overlay_stores h₀ hc₀ (Finset.mem_singleton_self s)
  have ht := overlay_stores h₀ hc₀ (Finset.mem_singleton_self t)
  have hsub : Subgraph (graphOf (pairData G ρ 0 s t)) G := pair_sub h₀ s t
  exact ⟨⟨hsub,fun hj => (hs [] (by simp [Valid]) (Nat.le_refl _) _ hj).mono
      (graphOf_mono Finset.subset_union_left)⟩,
    ⟨hsub,fun hj => (ht [] (by simp [Valid]) (Nat.le_refl _) _ hj).mono
      (graphOf_mono Finset.subset_union_right)⟩⟩

/-- The graph union preserves every replacement distance. Nonedges,
including repeated endpoint queries, are harmless inactive deletions. -/
theorem pair_all (hr : RPTS G 1 ρ) (hc : FamilyConsistent G 1 ρ) (ha : Restorable G 1 ρ)
    (s t : V) (e : Arc V) :
    distance ((graphOf (pairData G ρ 0 s t)).delete e) s t = distance (G.delete e) s t := by
  by_cases h : G.adj e.1 e.2
  · exact pair_correct (f := 0) hr hc ha s t (F := [e]) (by simp [Valid,h]) (by simp)
  have hsub : Subgraph (graphOf (pairData G ρ 0 s t)) G := pair_sub (hr.lower (Nat.zero_le _)) s t
  rw [Graph.delete_inactive (fun hh => h (hsub hh)),Graph.delete_inactive h]
  exact pair_correct (f := 0) hr hc ha s t (F := []) (by simp [Valid]) (by simp)

end RestorableShortestPaths.BFS
