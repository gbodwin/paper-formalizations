import RestorableShortestPaths.CoreWidth

/-!
# Algorithm 1 on a weighted adjacency table

The first loop computes and caches one outgoing tree per source. The
second loop iterates over ordered pairs of those cached records. It passes
only their two parent lists to the interval subroutine. The output is a
two-dimensional source-addressed directory of compact answers. An absent
source gives no entry. At a stored pair the answer itself can report
unreachability. There is no iteration over all input edges per pair.
-/

namespace RestorableShortestPaths.BFS

open Replacement

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {w : Arc V → Int}
    {ρ : Family V} {s t x y : V} {net : Network V} {S : List V} {E : Route V}

abbrev Cached (V : Type u) := V × History V
abbrev Directory (V : Type u) := V → V → Option (Answer V)

def cache (n : Nat) (net : Network V) (S : List V) : List (Cached V) :=
  S.map fun s => (s,track net s n)

def pairAnswer (n : Nat) (r q : Cached V) : Answer V :=
  solve n q.1 r.2 q.2 (pairArcs r.2 q.2)

def assemble (n : Nat) (trees : List (Cached V)) : Directory V :=
  let table := trees.map fun r =>
    let row := trees.map fun q => (q.1,some (pairAnswer n r q))
    (r.1,scatter (fun _ => none) row)
  scatter (fun _ _ => none) table

def compact (n : Nat) (net : Network V) (S : List V) : Directory V :=
  match S with
  | [] => fun _ _ => none
  | s::ss => assemble n (cache n net (s::ss))

def query (out : Directory V) (s t : V) (e : Arc V) : Option (Option Nat) :=
  (out s t).map fun a => a.ask e

theorem compact_eq (n : Nat) (net : Network V) (S : List V) (s t : V) :
    compact n net S s t =
      if s ∈ S ∧ t ∈ S then some (pairAnswer n (s,track net s n) (t,track net t n))
      else none := by
  cases S with
  | nil => simp [compact]
  | cons x xs =>
    simp only [compact,assemble,cache,List.map_map,Function.comp_def,scatter_get]
    by_cases hs : s ∈ x::xs
    · rw [ite_eq_left hs,scatter_get]
      simp only [hs,true_and]
    · rw [ite_eq_right hs]
      simp only [hs,false_and,ite_false]

variable [Fintype V]

theorem pair_answer_correct (hg : Generated G w (ρ [])) (hn : Represents G w net)
    (hr : RPTS G 1 ρ) (hc : FamilyConsistent G 1 ρ) (ha : Restorable G 1 ρ)
    (s t : V) (e : Arc V) :
    let n := Fintype.card V
    (pairAnswer n (s,track net s n) (t,track net t n)).ask e = distance (G.delete e) s t := by
  obtain ⟨hs,ht⟩ := pair_ready hr hc s t
  exact (solve_correct hg hn hs ht (pair_arcs hg hn hr s t) e).trans (pair_all hr hc ha s t e)

theorem compact_correct (hg : Generated G w (ρ [])) (hn : Represents G w net)
    (hr : RPTS G 1 ρ) (hc : FamilyConsistent G 1 ρ) (ha : Restorable G 1 ρ)
    (S : List V) (s t : V) (e : Arc V) :
    query (compact (Fintype.card V) net S) s t e =
      if s ∈ S ∧ t ∈ S then some (distance (G.delete e) s t) else none := by
  rw [query,compact_eq]
  split
  · exact congrArg some (pair_answer_correct hg hn hr hc ha s t e)
  · rfl

def algorithm1 (n : Nat) (E : Route V) (S : List V) : Directory V :=
  match S with
  | [] => fun _ _ => none
  | s::ss => compact n (network E) (s::ss)

theorem algorithm1_correct (h : Presentation G E) (S : List V) (s t : V) (e : Arc V) :
    query (algorithm1 (Fintype.card V) E S) s t e =
      if s ∈ S ∧ t ∈ S then some (distance (G.delete e) s t) else none := by
  obtain ⟨ρ,_,hg,hr,hc,ha⟩ := network_generated h
  have eq : algorithm1 (Fintype.card V) E S = compact (Fintype.card V) (network E) S := by
    cases S <;> rfl
  rw [eq]
  exact compact_correct hg (network_represents h) hr hc ha S s t e

/-- Materializing all entries explicitly is optional. It costs one
additional visit per triple (s,t,e), independent of the compact bound. -/
def materialize (out : Directory V) (S : List V) (E : Route V) :
    List (V × V × Arc V × Option (Option Nat)) :=
  S.flatMap fun s => S.flatMap fun t => E.map fun e => (s,t,e,query out s t e)

omit [Fintype V] in
theorem materialize_length (out : Directory V) (S : List V) (E : Route V) :
    (materialize out S E).length = S.length * (S.length * E.length) := by
  simp [materialize,List.length_flatMap,List.map_const']

theorem materialize_correct (h : Presentation G E) (S : List V) :
    materialize (algorithm1 (Fintype.card V) E S) S E =
      S.flatMap fun s => S.flatMap fun t => E.map fun e =>
        (s,t,e,some (distance (G.delete e) s t)) := by
  unfold materialize
  apply List.flatMap_congr
  intro s hs
  apply List.flatMap_congr
  intro t ht
  apply List.map_congr_left
  intro e _
  rw [algorithm1_correct h,ite_eq_left ⟨hs,ht⟩]

end RestorableShortestPaths.BFS
