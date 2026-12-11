import OnlineReachabilityPreservers.ComponentSplitCleaning
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.ExtremalCopyBounds
import OnlineReachabilityPreservers.RegularIncidenceMatchings

/-! Turn balanced colors into disjoint sublists and preserve bridge exclusion. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

private abbrev BiregularCell {I V : Type*} (paths : I → List V) :=
  {edge : I × V // edge.2 ∈ paths edge.1}

/-- A biregular path system partitions into sublists with uniform
length and degree within each layer. The coloring covers every original
incidence exactly once and does not reorder any row. -/
theorem exists_balanced_incidence_layer_sublists
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) (d l count : ℕ)
    (length : ∀ i, (paths i).length = l * count)
    (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card = d * count) :
    ∃ layers : Fin count → I → List V,
      (∀ c i, (layers c i).Sublist (paths i)) ∧
      (∀ c i, (layers c i).length = l) ∧
      (∀ c v, (occurrences (fun i => (layers c i).toFinset) v).card = d) ∧
      ∀ i v, v ∈ paths i ↔ ∃! c, v ∈ layers c i := by
  classical
  let E := BiregularCell paths
  let row (e : E) := e.val.1
  let column (e : E) := e.val.2
  have simpleCells : Function.Injective (fun e => (row e, column e)) := Subtype.val_injective
  have rowProj (s : Finset E) (i : I) (within : ∀ e ∈ s, row e = i) :
      (s.image column).card = s.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb eq
    exact simpleCells (Prod.ext ((within a ha).trans (within b hb).symm) eq)
  have colProj (s : Finset E) (v : V) (within : ∀ e ∈ s, column e = v) :
      (s.image row).card = s.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb eq
    exact simpleCells (Prod.ext eq ((within a ha).trans (within b hb).symm))
  have rowSize (i : I) : (univ.filter (fun e : E => row e = i)).card = l * count := by
    have labels : (univ.filter (fun e : E => row e = i)).image column = (paths i).toFinset := by
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨e, hrow, hcol⟩
        have := e.property
        change column e ∈ paths (row e) at this
        simpa only [hrow, hcol] using this
      · intro on
        exact ⟨⟨(i, v), on⟩, rfl, rfl⟩
    rw [← rowProj _ i (fun _ h => (mem_filter.mp h).2), labels,
      List.toFinset_card_of_nodup (simple i), length]
  have colSize (v : V) : (univ.filter (fun e : E => column e = v)).card = d * count := by
    have rows : (univ.filter (fun e : E => column e = v)).image row =
        occurrences (fun i => (paths i).toFinset) v := by
      ext i
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_occurrences, List.mem_toFinset]
      constructor
      · rintro ⟨e, hcol, hrow⟩
        have := e.property
        change column e ∈ paths (row e) at this
        simpa only [hrow, hcol] using this
      · intro on
        exact ⟨⟨(i, v), on⟩, rfl, rfl⟩
    rw [← colProj _ v (fun _ h => (mem_filter.mp h).2), rows, degree]
  obtain ⟨color, rowColors, colColors⟩ :=
    exists_balanced_coloring_of_biregular_incidences row column simpleCells d l count rowSize colSize
  let layers (c : Fin count) (i : I) :=
    (paths i).filter (fun v => if h : v ∈ paths i then decide (color ⟨(i, v), h⟩ = c) else false)
  have member (c : Fin count) (i : I) (v : V) :
      v ∈ layers c i ↔ ∃ h : v ∈ paths i, color ⟨(i, v), h⟩ = c := by
    by_cases on : v ∈ paths i <;> simp [layers, on]
  have sublist (c : Fin count) (i : I) : (layers c i).Sublist (paths i) := List.filter_sublist
  refine ⟨layers, sublist, ?_, ?_, ?_⟩
  · intro c i
    have labels : (univ.filter (fun e : E => row e = i ∧ color e = c)).image column =
        (layers c i).toFinset := by
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset, member]
      constructor
      · rintro ⟨⟨⟨j, u⟩, on⟩, ⟨hrow, hcolor⟩, hcol⟩
        change j = i at hrow
        change u = v at hcol
        subst j
        subst u
        exact ⟨on, hcolor⟩
      · rintro ⟨on, h⟩
        exact ⟨⟨(i, v), on⟩, ⟨rfl, h⟩, rfl⟩
    rw [← List.toFinset_card_of_nodup ((sublist c i).nodup (simple i)), ← labels,
      rowProj _ i (fun _ h => (mem_filter.mp h).2.1), rowColors]
  · intro c v
    have rows : (univ.filter (fun e : E => column e = v ∧ color e = c)).image row =
        occurrences (fun i => (layers c i).toFinset) v := by
      ext i
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_occurrences, List.mem_toFinset, member]
      constructor
      · rintro ⟨⟨⟨j, u⟩, on⟩, ⟨hcol, hcolor⟩, hrow⟩
        change j = i at hrow
        change u = v at hcol
        subst j
        subst u
        exact ⟨on, hcolor⟩
      · rintro ⟨on, h⟩
        exact ⟨⟨(i, v), on⟩, ⟨rfl, h⟩, rfl⟩
    rw [← rows, colProj _ v (fun _ h => (mem_filter.mp h).2.1), colColors]
  · intro i v
    constructor
    · intro on
      refine ⟨color ⟨(i, v), on⟩, (member _ _ _).mpr ⟨on, rfl⟩, ?_⟩
      intro c h
      obtain ⟨_, eq⟩ := (member _ _ _).mp h
      exact eq.symm
    · rintro ⟨c, on, _⟩
      exact (sublist c i).subset on

/-- Copy each vertex and split each row according to balanced colors.
The disjoint layers retain the original mass, preserve the supplied
full or half exclusion, and divide both degrees by the layer count. -/
theorem exists_biregular_path_layers {n p k count d l : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k) (long : 2 ≤ l)
    (length : ∀ i, (paths i).length = l * count)
    (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card = d * count) :
    ∃ clean : Fin (count * p) → List (Fin (count * n)),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      (∀ i, (clean i).length = l) ∧
      (∀ v, (occurrences (fun i => (clean i).toFinset) v).card = d) ∧
      (∑ i, (clean i).length) = ∑ i, (paths i).length := by
  obtain ⟨layers, sublist, len, deg, _⟩ :=
    exists_balanced_incidence_layer_sublists paths simple d l count length degree
  let family := disjointListFamilies layers
  have familySimple := disjointListFamilies_simple layers (fun c i => (sublist c i).nodup (simple i))
  have familyLegal := disjointListFamilies_admissible layers
    (fun c i => (sublist c i).nodup (simple i))
    (fun c => localOrderAdmissible_of_sublist simple (sublist c) allowed)
  let clean := relabelListPathsFin family
  obtain ⟨cleanSimple, cleanLegal, mass, degrees, lengths⟩ :=
    relabelListPathsFin_spec family familySimple familyLegal
  have cardEq (size : ℕ) : Fintype.card (Fin size ×ₗ Fin count) = count * size := by
    rw [← Fintype.card_congr (toLex : Fin size × Fin count ≃ Fin size ×ₗ Fin count), Fintype.card_prod]
    simp [Nat.mul_comm]
  have cleanLength (i : Fin (Fintype.card (Fin p ×ₗ Fin count))) : (clean i).length = l := by
    rw [lengths]
    simp [family, disjointListFamilies, len]
  have cleanDegree (v : Fin (Fintype.card (Fin n ×ₗ Fin count))) :
      (occurrences (fun i => (clean i).toFinset) v).card = d := by
    rw [degrees]
    exact (disjointListFamilies_degree layers _).trans (deg _ _)
  have cleanHalf : HalfBridgeFree (SourceAudit.BeforeIn clean) k := by
    cases half
    · exact (show BridgeFree (SourceAudit.BeforeIn clean) k from cleanLegal).halfFree
    · exact cleanLegal
  have cleanInj := nontrivial_halfFree_paths_injective cleanSimple
    (fun i => (cleanLength i).symm ▸ long) two cleanHalf
  have cleanValid (i : Fin (Fintype.card (Fin p ×ₗ Fin count))) : clean i ≠ [] ∧ (clean i).Nodup := by
    refine ⟨List.length_pos_iff.mp ?_, cleanSimple i⟩
    rw [cleanLength]
    omega
  have cleanMass : (∑ i, (clean i).length) = ∑ i, (paths i).length := by
    rw [mass, disjointListFamilies_mass]
    simp [len, length]
    ring
  rw [← cardEq n, ← cardEq p]
  exact ⟨clean, cleanInj, cleanValid, cleanLegal, cleanLength, cleanDegree, cleanMass⟩

/-- A selected biregular subsystem can be split within both external
budgets and at the starting-average caps when its divided degrees fit
those caps. The split keeps the entire selected mass. -/
theorem frozen_biregular_path_layers {n p k count d l N P M : ℕ} {half : Bool}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (two : 2 ≤ k) (long : 2 ≤ l)
    (length : ∀ i, (paths i).length = l * count)
    (degree : ∀ v, (occurrences (fun i => (paths i).toFinset) v).card = d * count)
    (positiveN : 0 < N) (positiveP : 0 < P) (nFit : count * n ≤ N) (pFit : count * p ≤ P)
    (degreeLower : M ≤ 4 * d * N) (degreeUpper : d * N ≤ 4 * M)
    (lengthLower : M ≤ 4 * l * P) (lengthUpper : l * P ≤ 4 * M) :
    ∃ n' ≤ N, ∃ p' ≤ P, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ frozenListCaps N P M clean ∧
      (∑ i, (clean i).length) = ∑ i, (paths i).length := by
  obtain ⟨clean, unique, valid, legal, rowSize, colSize, mass⟩ :=
    exists_biregular_path_layers paths simple allowed two long length degree
  have caps (budget value : ℕ) (positive : 0 < budget)
      (lower : M ≤ 4 * value * budget) (upper : value * budget ≤ 4 * M) :
      (M : ℝ) / (4 * (budget : ℝ)) ≤ (value : ℝ) ∧
      (value : ℝ) ≤ 4 * (M : ℝ) / (budget : ℝ) := by
    have pos : (0 : ℝ) < budget := by exact_mod_cast positive
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      rw [show (value : ℝ) * (4 * budget) = 4 * value * budget by ring]
      exact_mod_cast lower
    · apply (le_div_iff₀ pos).mpr
      exact_mod_cast upper
  refine ⟨_, nFit, _, pFit, clean, unique, valid, legal, ?_, mass⟩
  exact ⟨fun v => by rw [colSize]; exact caps N d positiveN degreeLower degreeUpper,
    fun i => by rw [rowSize]; exact caps P l positiveP lengthLower lengthUpper⟩

end OnlineReachabilityPreservers
