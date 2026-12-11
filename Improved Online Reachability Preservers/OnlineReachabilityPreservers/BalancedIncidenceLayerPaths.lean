import OnlineReachabilityPreservers.BoundedIncidenceColoring
import OnlineReachabilityPreservers.CommonPartitionCleaning
import OnlineReachabilityPreservers.ComponentSplitCleaning
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.ExtremalCopyBounds
import OnlineReachabilityPreservers.RegularIncidenceMatchings

/-! Turn balanced colors into disjoint sublists and preserve bridge exclusion. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

private abbrev LayerIncidence {I V : Type*} (paths : I → List V) :=
  {edge : I × V // edge.2 ∈ paths edge.1}

private theorem incidence_sublists_of_coloring
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) {count : ℕ}
    (color : LayerIncidence paths → Fin count) :
    ∃ layers : Fin count → I → List V,
      (∀ c i, (layers c i).Sublist (paths i)) ∧
      (∀ c i, (layers c i).length =
        (univ.filter (fun e : LayerIncidence paths => e.val.1 = i ∧ color e = c)).card) ∧
      (∀ c v, (occurrences (fun i => (layers c i).toFinset) v).card =
        (univ.filter (fun e : LayerIncidence paths => e.val.2 = v ∧ color e = c)).card) ∧
      ∀ i v, v ∈ paths i ↔ ∃! c, v ∈ layers c i := by
  classical
  let E := LayerIncidence paths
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
      rowProj _ i (fun _ h => (mem_filter.mp h).2.1)]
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
    rw [← rows, colProj _ v (fun _ h => (mem_filter.mp h).2.1)]
  · intro i v
    constructor
    · intro on
      refine ⟨color ⟨(i, v), on⟩, (member _ _ _).mpr ⟨on, rfl⟩, ?_⟩
      intro c h
      obtain ⟨_, eq⟩ := (member _ _ _).mp h
      exact eq.symm
    · rintro ⟨c, on, _⟩
      exact (sublist c i).subset on

private theorem path_incidence_sizes
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) :
    (∀ i, (univ.filter (fun e : LayerIncidence paths => e.val.1 = i)).card = (paths i).length) ∧
    (∀ v, (univ.filter (fun e : LayerIncidence paths => e.val.2 = v)).card =
      (occurrences (fun i => (paths i).toFinset) v).card) := by
  classical
  let E := LayerIncidence paths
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
  have rowSize (i : I) : (univ.filter (fun e : E => row e = i)).card = (paths i).length := by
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
      List.toFinset_card_of_nodup (simple i)]
  have colSize (v : V) : (univ.filter (fun e : E => column e = v)).card = (occurrences (fun i => (paths i).toFinset) v).card := by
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
    rw [← colProj _ v (fun _ h => (mem_filter.mp h).2), rows]
  exact ⟨rowSize, colSize⟩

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
  obtain ⟨rowSize, colSize⟩ := path_incidence_sizes paths simple
  obtain ⟨color, rowColors, colColors⟩ :=
    exists_balanced_coloring_of_biregular_incidences
      (fun e : LayerIncidence paths => e.val.1) (fun e => e.val.2) Subtype.val_injective d l count
      (fun i => (rowSize i).trans (length i)) (fun v => (colSize v).trans (degree v))
  obtain ⟨layers, sublist, rowCount, colCount, partition⟩ := incidence_sublists_of_coloring paths simple color
  exact ⟨layers, sublist, fun c i => (rowCount c i).trans (rowColors i c),
    fun c v => (colCount c v).trans (colColors v c), partition⟩

private theorem equitable_positive_layers_card {count m : ℕ} (positive : 0 < count)
    (loads : Fin count → ℕ) (total : ∑ c, loads c = m)
    (localBounds : ∀ c, m / count ≤ loads c ∧ loads c ≤ (m + count - 1) / count) :
    (univ.filter (fun c => 0 < loads c)).card = min count m := by
  by_cases covers : count ≤ m
  · have pos (c : Fin count) : 0 < loads c := (Nat.div_pos covers positive).trans_le (localBounds c).1
    simp [pos, min_eq_left covers]
  · have small : (m + count - 1) / count < 2 :=
      (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
    calc
      _ = ∑ c : Fin count, if 0 < loads c then 1 else 0 := by
        simp only [Finset.sum_boole, Nat.cast_id]
      _ = ∑ c, loads c := by
        apply Finset.sum_congr rfl
        intro c _
        have unit := (localBounds c).2.trans_lt small
        split <;> omega
      _ = _ := by rw [total, min_eq_right (by omega)]

private theorem sum_color_fiber_counts {E : Type*} [Fintype E] {count : ℕ}
    (color : E → Fin count) (selected : E → Prop) [DecidablePred selected] :
    (∑ c, (univ.filter (fun e => selected e ∧ color e = c)).card) = (univ.filter selected).card := by
  simpa only [filter_filter] using (card_eq_sum_card_fiberwise (f := color)
    (s := Finset.univ.filter selected) (t := Finset.univ) (fun _ _ => mem_univ _)).symm

/-- Stable color sublists partition every path system without a degree
assumption. At each vertex and each path, every layer has floor or ceiling
of the original incidence count divided by the number of layers. Each
endpoint has exactly the smaller of its original count and the number
of layers in occupied copies. -/
theorem exists_equitable_incidence_layer_sublists
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (paths : I → List V) (simple : ∀ i, (paths i).Nodup) {count : ℕ} (positive : 0 < count) :
    ∃ layers : Fin count → I → List V,
      (∀ c i, (layers c i).Sublist (paths i)) ∧
      (∀ c i, (paths i).length / count ≤ (layers c i).length ∧
        (layers c i).length ≤ ((paths i).length + count - 1) / count) ∧
      (∀ c v,
        let m := (occurrences (fun i => (paths i).toFinset) v).card
        let k := (occurrences (fun i => (layers c i).toFinset) v).card
        m / count ≤ k ∧ k ≤ (m + count - 1) / count) ∧
      (∀ i, (∑ c, (layers c i).length) = (paths i).length ∧
        (univ.filter (fun c => layers c i ≠ [])).card = min count (paths i).length) ∧
      (∀ v,
        let m := (occurrences (fun i => (paths i).toFinset) v).card
        let load (c : Fin count) := (occurrences (fun i => (layers c i).toFinset) v).card
        (∑ c, load c) = m ∧ (univ.filter (fun c => 0 < load c)).card = min count m) ∧
      ∀ i v, v ∈ paths i ↔ ∃! c, v ∈ layers c i := by
  classical
  obtain ⟨rowSize, colSize⟩ := path_incidence_sizes paths simple
  obtain ⟨color, rowColors, colColors⟩ :=
    exists_equitable_bipartite_incidence_coloring (fun e : LayerIncidence paths => e.val.1)
      (fun e => e.val.2) Subtype.val_injective positive
  obtain ⟨layers, sublist, rowCount, colCount, partition⟩ := incidence_sublists_of_coloring paths simple color
  have rowBounds (c : Fin count) (i : I) : (paths i).length / count ≤ (layers c i).length ∧
      (layers c i).length ≤ ((paths i).length + count - 1) / count := by
    simpa only [← rowSize i, rowCount c i] using rowColors i c
  have colBounds (c : Fin count) (v : V) :
      let m := (occurrences (fun i => (paths i).toFinset) v).card
      let k := (occurrences (fun i => (layers c i).toFinset) v).card
      m / count ≤ k ∧ k ≤ (m + count - 1) / count := by
    simpa only [← colSize v, colCount c v] using colColors v c
  refine ⟨layers, sublist, rowBounds, colBounds, ?_, ?_, partition⟩
  · intro i
    have total : (∑ c, (layers c i).length) = (paths i).length := by
      rw [← rowSize i]
      calc
        _ = ∑ c, (univ.filter (fun e : LayerIncidence paths => e.val.1 = i ∧ color e = c)).card :=
          Finset.sum_congr rfl fun c _ => rowCount c i
        _ = _ := sum_color_fiber_counts color (fun e => e.val.1 = i)
    refine ⟨total, ?_⟩
    simpa only [List.length_pos_iff] using
      equitable_positive_layers_card positive (fun c => (layers c i).length) total (fun c => rowBounds c i)
  · intro v
    let load (c : Fin count) := (occurrences (fun i => (layers c i).toFinset) v).card
    have total : (∑ c, load c) = (occurrences (fun i => (paths i).toFinset) v).card := by
      rw [← colSize v]
      calc
        _ = ∑ c, (univ.filter (fun e : LayerIncidence paths => e.val.2 = v ∧ color e = c)).card :=
          Finset.sum_congr rfl fun c _ => colCount c v
        _ = _ := sum_color_fiber_counts color (fun e => e.val.2 = v)
    exact ⟨total, equitable_positive_layers_card positive load total (fun c => colBounds c v)⟩

private theorem card_filter_lex_fibers {A B : Type*} [Fintype A] [Fintype B]
    (P : A → B → Prop) [DecidableRel P] :
    (univ.filter (fun x : A ×ₗ B => P (ofLex x).1 (ofLex x).2)).card =
      ∑ a, (univ.filter (fun b => P a b)).card := by
  classical
  calc
    _ = ∑ x : A ×ₗ B, if P (ofLex x).1 (ofLex x).2 then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ x : A × B, if P x.1 x.2 then 1 else 0 :=
      (Equiv.sum_comp (toLex : A × B ≃ A ×ₗ B) _).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Finset.sum_boole, Nat.cast_id]

/-- Equitable layers retain every incidence and the supplied bridge
exclusion. The two occupied support counts are exactly the sums of the
original local counts truncated at the number of layers. -/
theorem exists_equitable_path_layers_with_occupied_counts
    {n p count k : ℕ} {half : Bool} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible half k paths)
    (positive : 0 < count) :
    ∃ family : (Fin p ×ₗ Fin count) → List (Fin n ×ₗ Fin count),
      (∀ i, (family i).Nodup) ∧ localOrderAdmissible half k family ∧
      (∑ i, (family i).length) = (∑ i, (paths i).length) ∧
      (activeListIndices family).card = ∑ i, min count (paths i).length ∧
      (activeListVertices family).card =
        ∑ v, min count (occurrences (fun i => (paths i).toFinset) v).card ∧
      (∀ i, (paths (ofLex i).1).length / count ≤ (family i).length ∧
        (family i).length ≤ ((paths (ofLex i).1).length + count - 1) / count) ∧
      ∀ v,
        let m := (occurrences (fun i => (paths i).toFinset) (ofLex v).1).card
        let q := (occurrences (fun i => (family i).toFinset) v).card
        m / count ≤ q ∧ q ≤ (m + count - 1) / count := by
  obtain ⟨layers, sublist, rows, degrees, rowsTotal, colsTotal, _⟩ :=
    exists_equitable_incidence_layer_sublists paths simple positive
  let family := disjointListFamilies layers
  have layerSimple (c : Fin count) (i : Fin p) := (sublist c i).nodup (simple i)
  have layerLegal (c : Fin count) := localOrderAdmissible_of_sublist simple (sublist c) allowed
  refine ⟨family, disjointListFamilies_simple layers layerSimple,
    disjointListFamilies_admissible layers layerSimple layerLegal, ?_, ?_, ?_, ?_, ?_⟩
  · change (∑ i, (disjointListFamilies layers i).length) = _
    rw [disjointListFamilies_mass, sum_comm]
    exact sum_congr rfl fun i _ => (rowsTotal i).1
  · have same : activeListIndices family =
        univ.filter (fun x : Fin p ×ₗ Fin count => layers (ofLex x).2 (ofLex x).1 ≠ []) := by
        ext x
        simp [activeListIndices, family, disjointListFamilies]
    rw [same, card_filter_lex_fibers (fun i c => layers c i ≠ [])]
    exact sum_congr rfl fun i _ => (rowsTotal i).2
  · have same : activeListVertices family = univ.filter (fun x : Fin n ×ₗ Fin count =>
        0 < (occurrences (fun i => (layers (ofLex x).2 i).toFinset) (ofLex x).1).card) := by
        ext v
        simp only [mem_filter, mem_univ, true_and]
        rw [← disjointListFamilies_degree layers v, Finset.card_pos]
        simp [activeListVertices, family, Finset.Nonempty, mem_occurrences]
    rw [same, card_filter_lex_fibers (fun v c =>
      0 < (occurrences (fun i => (layers c i).toFinset) v).card)]
    exact sum_congr rfl fun v _ => (colsTotal v).2
  · intro i
    simpa [family, disjointListFamilies] using rows (ofLex i).2 (ofLex i).1
  · intro v
    have atVertex := disjointListFamilies_degree layers v
    dsimp only
    rw [atVertex]
    exact degrees (ofLex v).2 (ofLex v).1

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
