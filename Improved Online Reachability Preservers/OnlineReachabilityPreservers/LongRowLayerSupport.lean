import OnlineReachabilityPreservers.ForestLayerMerging

/-! Short rows contribute no comparisons in layer gluing. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph
local notation "Before" => SourceAudit.BeforeIn

private def withoutShortRow {V : Type*} (row : List V) : List V :=
  if 2 ≤ row.length then row else []

private theorem before_two_le_length {I V : Type*} [DecidableEq V] {paths : I → List V}
    {i : I} {u v : V} (cmp : Before paths i u v) : 2 ≤ (paths i).length := by
  have right := List.idxOf_lt_length_of_mem cmp.2.1
  have ordered := cmp.2.2
  omega

private theorem before_withoutShortRows {I V : Type*} [DecidableEq V] (paths : I → List V) :
    Before (fun i => withoutShortRow (paths i)) = Before paths := by
  funext i u v
  apply propext
  by_cases long : 2 ≤ (paths i).length
  · simp [SourceAudit.BeforeIn, withoutShortRow, long]
  · exact ⟨fun cmp => by simp [withoutShortRow, long, SourceAudit.BeforeIn] at cmp,
      fun cmp => (long (before_two_le_length cmp)).elim⟩

private theorem admissible_withoutShortRows {I V : Type*} [LinearOrder I] [DecidableEq V]
    (paths : I → List V) (half : Bool) (k : ℕ) :
    localOrderAdmissible half k (fun i => withoutShortRow (paths i)) ↔
      localOrderAdmissible half k paths := by
  cases half <;> simp only [localOrderAdmissible, before_withoutShortRows]

private theorem gluedListFamilies_withoutShortRows {I V W C : Type*}
    (paths : C → I → List V) (embed : C → V ↪ W) :
    gluedListFamilies (fun c i => withoutShortRow (paths c i)) embed =
      fun i => withoutShortRow (gluedListFamilies paths embed i) := by
  funext i
  by_cases h : 2 ≤ (paths (ofLex i).2 (ofLex i).1).length <;>
    simp [withoutShortRow, gluedListFamilies, h]

/-- For the local guard on gluing, the support graph needs to include
only labels in rows with at least two vertices. Shorter rows
contribute no bridge comparison and are retained in the output. -/
theorem gluedListFamilies_admissible_of_safe_long_row_support
    {I V W C : Type*} [LinearOrder I] [LinearOrder C] [DecidableEq V] [DecidableEq W]
    (paths : C → I → List V) (embed : C → V ↪ W) (simple : ∀ c i, (paths c i).Nodup)
    (support : C → List W)
    (contained : ∀ c i w, 2 ≤ (paths c i).length →
      w ∈ (paths c i).map (embed c) → w ∈ support c)
    {k : ℕ} {half : Bool} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (safe : ∀ c e i j w, c ≠ e →
      2 ≤ (paths c i).length → 2 ≤ (paths e j).length →
      w ∈ (paths c i).map (embed c) → w ∈ (paths e j).map (embed e) →
      NoShortCycleAt (pathIncidenceGraph support) k (.inl c) ∨
      NoShortCycleAt (pathIncidenceGraph support) k (.inl e)) :
    localOrderAdmissible half k (gluedListFamilies paths embed) := by
  let long (c : C) (i : I) := withoutShortRow (paths c i)
  have simpleLong (c : C) (i : I) : (long c i).Nodup := by
    by_cases h : 2 ≤ (paths c i).length <;> simp [long, withoutShortRow, h, simple]
  have memberLong (c : C) (i : I) {w : W} (member : w ∈ (long c i).map (embed c)) :
      2 ≤ (paths c i).length ∧ w ∈ (paths c i).map (embed c) := by
    by_cases h : 2 ≤ (paths c i).length
    · exact ⟨h, by simpa [long, withoutShortRow, h] using member⟩
    · simp [long, withoutShortRow, h] at member
  have admitted := gluedListFamilies_admissible_of_safe_shared_labels long embed simpleLong support
    (fun c i w member => contained c i w (memberLong c i member).1 (memberLong c i member).2)
    (fun c => (admissible_withoutShortRows (paths c) half k).mpr (allowed c))
    (fun c e i j w distinct _ _ leftMem rightMem =>
      safe c e i j w distinct (memberLong c i leftMem).1 (memberLong e j rightMem).1
        (memberLong c i leftMem).2 (memberLong e j rightMem).2)
  change localOrderAdmissible half k (gluedListFamilies (fun c i => withoutShortRow (paths c i)) embed) at admitted
  rw [gluedListFamilies_withoutShortRows] at admitted
  exact (admissible_withoutShortRows _ half k).mp admitted

/-- Global girth of the support of rows with at least two vertices
suffices for gluing all rows. -/
theorem gluedListFamilies_admissible_of_long_row_support_girth
    {I V W C : Type*} [LinearOrder I] [LinearOrder C] [DecidableEq V] [DecidableEq W]
    (paths : C → I → List V) (embed : C → V ↪ W) (simple : ∀ c i, (paths c i).Nodup)
    (support : C → List W)
    (contained : ∀ c i w, 2 ≤ (paths c i).length →
      w ∈ (paths c i).map (embed c) → w ∈ support c)
    {k : ℕ} {half : Bool} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (girth : ((2 * k : ℕ) : ℕ∞) < (pathIncidenceGraph support).egirth) :
    localOrderAdmissible half k (gluedListFamilies paths embed) := by
  refine gluedListFamilies_admissible_of_safe_long_row_support paths embed simple support contained allowed ?_
  intro c _ _ _ _ _ _ _ _ _
  exact Or.inl fun _ cycle => ENat.natCast_lt_natCast.mp (girth.trans_le cycle.egirth_le_length)

/-- The forest guard need only contain selected copies that occur in
rows with at least two vertices. Choices for copies used exclusively in
singleton rows are unconstrained by the forest. -/
theorem forestMergedListFamilies_admissible_of_long_row_forest {I V C : Type*}
    [Fintype I] [Fintype V] [LinearOrder I] [LinearOrder V] [LinearOrder C]
    (paths : C → I → List V) (chosen guard : V → Finset C)
    (simple : ∀ c i, (paths c i).Nodup)
    {k : ℕ} {half : Bool} (allowed : ∀ c, localOrderAdmissible half k (paths c))
    (containsChosen : ∀ c i v, 2 ≤ (paths c i).length → v ∈ paths c i → c ∈ chosen v → c ∈ guard v)
    (forest : (pathIncidenceGraph (chosenLayerSupports guard)).IsAcyclic) :
    localOrderAdmissible half k (coalescedListFamilies paths (forestMergeTags chosen)) := by
  let long (c : C) (i : I) := withoutShortRow (paths c i)
  have containsLong (c : C) (i : I) (v : V) (on : v ∈ long c i) (sel : c ∈ chosen v) :
      c ∈ guard v := by
    by_cases h : 2 ≤ (paths c i).length
    · exact containsChosen c i v h (by simpa [long, withoutShortRow, h] using on) sel
    · simp [long, withoutShortRow, h] at on
  have acyclic := coalescedLayerSupports_acyclic_of_supported_chosen_forest
    long chosen guard containsLong forest
  have simpleLong (c : C) (i : I) : (long c i).Nodup := by
    by_cases h : 2 ≤ (paths c i).length <;> simp [long, withoutShortRow, h, simple]
  have admitted := coalescedListFamilies_admissible_of_girth long (forestMergeTags chosen) simpleLong
    (fun c => (admissible_withoutShortRows (paths c) half k).mpr (allowed c))
    (by rw [acyclic.egirth_eq_top]; exact ENat.natCast_lt_top _)
  change localOrderAdmissible half k
    (gluedListFamilies (fun c i => withoutShortRow (paths c i)) (coalescedVertexEmbedding (forestMergeTags chosen))) at admitted
  rw [gluedListFamilies_withoutShortRows] at admitted
  exact (admissible_withoutShortRows _ half k).mp admitted

end OnlineReachabilityPreservers
