import OnlineReachabilityPreservers.SingletonLayerMerging
import OnlineReachabilityPreservers.SpanningLayerForest

/-! Forest mergers when each component supplies at most one chosen label. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

/-- When each layer selects at most one vertex label, the selected
incidence graph is a disjoint union of stars and isolated vertices. -/
theorem chosenLayerSupports_acyclic_of_one_label_per_layer {V C : Type*}
    [Fintype V] [LinearOrder V] [DecidableEq C]
    (chosen : V → Finset C)
    (unique : ∀ c v w, c ∈ chosen v → c ∈ chosen w → v = w) :
    (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic := by
  let G := pathIncidenceGraph (chosenLayerSupports chosen)
  have impossible {c : C} (cycle : G.Walk (.inl c) (.inl c)) (isCycle : cycle.IsCycle) : False := by
    have forward := cycle.adj_snd isCycle.not_nil
    have backward := (cycle.adj_penultimate isCycle.not_nil).symm
    generalize hFirst : cycle.snd = a at forward
    generalize hLast : cycle.penultimate = b at backward
    cases a with
    | inl d => exact forward.elim
    | inr v =>
      cases b with
      | inl d => exact backward.elim
      | inr w =>
        have hv : c ∈ chosen v := by simpa [chosenLayerSupports] using (show v ∈ chosenLayerSupports chosen c from forward)
        have hw : c ∈ chosen w := by simpa [chosenLayerSupports] using (show w ∈ chosenLayerSupports chosen c from backward)
        exact isCycle.snd_ne_penultimate (by rw [hFirst, hLast, unique c v w hv hw])
  intro x cycle isCycle
  cases x with
  | inl c => exact impossible cycle isCycle
  | inr v =>
    have starts := cycle.adj_snd isCycle.not_nil
    have member : cycle.snd ∈ cycle.support := by
      rw [cycle.snd_eq_support_getElem_one isCycle.not_nil]
      exact List.getElem_mem _
    generalize first : cycle.snd = a at starts member
    cases a with
    | inl c => exact impossible (cycle.rotate (.inl c) member) (isCycle.rotate member)
    | inr w => exact starts.elim


private theorem mem_occupiedLabelLayers {I V C : Type*} [Fintype I] [Fintype C]
    [LinearOrder I] [DecidableEq V] {rows : C → I → List V} {v : V} {c : C} :
    c ∈ occupiedLabelLayers rows v ↔ ∃ i, v ∈ rows c i := by
  simp [occupiedLabelLayers, card_pos, Finset.Nonempty, mem_occurrences]

/-- The per-label occupied copy counts and per-layer occupied vertex
counts sum to the same total. -/
theorem sum_occupiedLabelLayers_card_eq {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    [LinearOrder I] [LinearOrder V] (paths : C → I → List V) :
    (∑ v, (occupiedLabelLayers paths v).card) = ∑ c, (activeListVertices (paths c)).card := by
  have count (v : V) : occupiedLabelLayers paths v = occurrences (fun c => activeListVertices (paths c)) v := by
    ext c
    rw [mem_occupiedLabelLayers, mem_occurrences]
    simp [activeListVertices]
  simp_rw [count]
  exact sum_occurrences _

/-- The row at each center of one of the two original layers. Its second
label belongs exclusively to this layer. -/
def starOriginalRows {m : ℕ} (c : Fin 2) (i : Fin m) : List (Fin m ×ₗ Fin 3) :=
  [toLex (i, 0), toLex (i, c.succ)]

/-- At each center the two row copies now belong to separate components. -/
def starRefinedRows {m : ℕ} (tag : Fin m ×ₗ Fin 2) (i : Fin m) : List (Fin m ×ₗ Fin 3) :=
  if (ofLex tag).1 = i then starOriginalRows (ofLex tag).2 i else []

/-- Merge the two copies of every center label. -/

def starRefinedChoice {m : ℕ} (v : Fin m ×ₗ Fin 3) : Finset (Fin m ×ₗ Fin 2) :=
  if (ofLex v).2 = 0 then univ.filter (fun t => (ofLex t).1 = (ofLex v).1) else ∅

private theorem starRefinedChoice_unique {m : ℕ} (c : Fin m ×ₗ Fin 2) (v w : Fin m ×ₗ Fin 3)
    (hv : c ∈ starRefinedChoice v) (hw : c ∈ starRefinedChoice w) : v = w := by
  have shape (x : Fin m ×ₗ Fin 3) (hx : c ∈ starRefinedChoice x) :
      (ofLex x).2 = 0 ∧ (ofLex c).1 = (ofLex x).1 := by
    by_cases h : (ofLex x).2 = 0 <;> simp [starRefinedChoice, h] at hx ⊢
    exact hx
  obtain ⟨vZero, cv⟩ := shape v hv
  obtain ⟨wZero, cw⟩ := shape w hw
  exact ofLex.injective (Prod.ext (cv.symm.trans cw) (vZero.trans wZero.symm))

private theorem starRefinedChoice_occupied {m : ℕ} (v : Fin m ×ₗ Fin 3) :
    starRefinedChoice v ⊆ occupiedLabelLayers starRefinedRows v := by
  intro tag h
  by_cases hv : (ofLex v).2 = 0
  · have same : (ofLex tag).1 = (ofLex v).1 := by simpa [starRefinedChoice, hv] using h
    apply mem_occupiedLabelLayers.mpr
    refine ⟨(ofLex tag).1, ?_⟩
    have eq : v = toLex ((ofLex tag).1, (0 : Fin 3)) :=
      ofLex.injective (Prod.ext same.symm hv)
    simp [starRefinedRows, starOriginalRows, eq]
  · simp [starRefinedChoice, hv] at h

private theorem starRefinedChoice_center_card {m : ℕ} (i : Fin m) :
    (starRefinedChoice (toLex (i, (0 : Fin 3)))).card = 2 := by
  let tag : Fin 2 ↪ Fin m ×ₗ Fin 2 :=
    ⟨fun b => toLex (i, b), fun _ _ eq => congrArg (fun t => (ofLex t).2) eq⟩
  have exactCopies : starRefinedChoice (toLex (i, (0 : Fin 3))) = univ.map tag := by
    ext c
    change c ∈ ((univ : Finset (Fin m ×ₗ Fin 2)).filter (fun t => (ofLex t).1 = i)) ↔ c ∈ univ.map tag
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro first
      exact ⟨(ofLex c).2, ofLex.injective (Prod.ext first.symm rfl)⟩
    · rintro ⟨b, rfl⟩
      rfl
  rw [exactCopies, card_map, card_univ, Fintype.card_fin]

private theorem starRefinedRows_active {m : ℕ} (c : Fin m ×ₗ Fin 2) :
    (activeListVertices (starRefinedRows c)).card = 2 := by
  let i := (ofLex c).1
  let a : Fin m ×ₗ Fin 3 := toLex (i, 0)
  let b : Fin m ×ₗ Fin 3 := toLex (i, (ofLex c).2.succ)
  have exactSet : activeListVertices (starRefinedRows c) = {a, b} := by
    ext v
    change v ∈ (univ.biUnion fun j : Fin m => (starRefinedRows c j).toFinset) ↔ _
    simp only [mem_biUnion, mem_univ, true_and, List.mem_toFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨j, on⟩
      by_cases h : i = j
      · subst j
        simpa [starRefinedRows, starOriginalRows, i, a, b] using on
      · simp [starRefinedRows, ← show i = (ofLex c).1 from rfl, h] at on
    · intro on
      exact ⟨i, by simpa [starRefinedRows, starOriginalRows, i, a, b] using on⟩
  have different : a ≠ b := fun eq => (Fin.succ_ne_zero _)
    (congrArg (fun w => (ofLex w).2) eq).symm
  rw [exactSet, card_insert_of_notMem (by simpa using different), card_singleton]

/-- The two-color example has one two-vertex row per color at each
center. Refining by its nonempty components permits all center copies
to be merged, saving one occupied label for each center. -/
theorem star_refined_component_mergers_count (m : ℕ) :
    (∑ v, (occupiedLabelLayers (@starRefinedRows m) v).card) = 4 * m ∧
    (pathIncidenceGraph (chosenLayerSupports (@starRefinedChoice m))).IsAcyclic ∧
    (activeListVertices (coalescedListFamilies (@starRefinedRows m) (forestMergeTags starRefinedChoice))).card = 3 * m := by
  have total : (∑ v, (occupiedLabelLayers (@starRefinedRows m) v).card) = 4 * m := by
    rw [sum_occupiedLabelLayers_card_eq]
    simp only [starRefinedRows_active, sum_const, smul_eq_mul, card_univ]
    change Fintype.card (Fin m × Fin 2) * 2 = _
    simp [Fintype.card_prod]
    omega
  refine ⟨total, chosenLayerSupports_acyclic_of_one_label_per_layer starRefinedChoice
    starRefinedChoice_unique, ?_⟩
  have savings (v : Fin m ×ₗ Fin 3) :
      ((occupiedLabelLayers starRefinedRows v ∩ starRefinedChoice v).card - 1) =
        if (ofLex v).2 = 0 then 1 else 0 := by
    rw [inter_eq_right.mpr (starRefinedChoice_occupied v)]
    by_cases h : (ofLex v).2 = 0
    · have eq : v = toLex ((ofLex v).1, (0 : Fin 3)) := ofLex.injective (Prod.ext rfl h)
      have count := congrArg (fun w => (starRefinedChoice w).card) eq
      rw [starRefinedChoice_center_card] at count
      simp [count, h]
    · simp [starRefinedChoice, h]
  have saved : (∑ v : Fin m ×ₗ Fin 3, if (ofLex v).2 = 0 then (1 : ℕ) else 0) = m := by
    rw [← (Equiv.sum_comp (toLex : Fin m × Fin 3 ≃ Fin m ×ₗ Fin 3) _), Fintype.sum_prod_type]
    have one : (∑ y : Fin 3, if y = 0 then (1 : ℕ) else 0) = 1 := by decide
    change (∑ _x : Fin m, (∑ y : Fin 3, if y = 0 then (1 : ℕ) else 0)) = m
    simp [one]
  let cost (v : Fin m ×ₗ Fin 3) := (occupiedLabelLayers starRefinedRows v).card -
    ((occupiedLabelLayers starRefinedRows v ∩ starRefinedChoice v).card - 1)
  let back (v : Fin m ×ₗ Fin 3) := if (ofLex v).2 = 0 then (1 : ℕ) else 0
  have exactSum : (∑ v, cost v) + m = 4 * m := by
    calc
      _ = (∑ v, cost v) + ∑ v, back v := congrArg _ saved.symm
      _ = ∑ v, (cost v + back v) := sum_add_distrib.symm
      _ = ∑ v, (occupiedLabelLayers starRefinedRows v).card := by
        apply sum_congr rfl
        intro v _
        dsimp [cost, back]
        rw [← savings]
        have contained : (occupiedLabelLayers starRefinedRows v ∩ starRefinedChoice v).card ≤
            (occupiedLabelLayers starRefinedRows v).card := card_le_card inter_subset_left
        omega
      _ = _ := total
  rw [forestMergedListFamilies_activeVertices_card]
  change (∑ v, cost v) = _
  omega


/-- Inside either original layer, different rows use disjoint sets of
labels. The index of the center therefore determines its component. -/
theorem star_original_row_components {m : ℕ} (c : Fin 2) (i j : Fin m) :
    (pathIncidenceGraph (starOriginalRows c)).Reachable (.inl i) (.inl j) ↔ i = j := by
  let G := pathIncidenceGraph (starOriginalRows (m := m) c)
  let center : Fin m ⊕ (Fin m ×ₗ Fin 3) → Fin m := Sum.elim id (fun v => (ofLex v).1)
  have onLabel {a : Fin m} {v : Fin m ×ₗ Fin 3} (on : v ∈ starOriginalRows c a) :
      a = (ofLex v).1 := by
    simp only [starOriginalRows, List.mem_cons, List.not_mem_nil, or_false] at on
    rcases on with rfl | rfl <;> rfl
  have localEq {x y} (edge : G.Adj x y) : center x = center y := by
    cases x <;> cases y
    next => exact edge.elim
    next => exact onLabel edge
    next => exact (onLabel edge).symm
    next => exact edge.elim
  have same {x y} (walk : G.Walk x y) : center x = center y := by
    induction walk with
    | nil => rfl
    | cons edge _ ih => exact (localEq edge).trans ih
  exact ⟨fun ⟨walk⟩ => same walk, fun eq => eq ▸ Reachable.rfl⟩

private theorem starOriginalRows_active {m : ℕ} (c : Fin 2) :
    (activeListVertices (starOriginalRows (m := m) c)).card = 2 * m := by
  let put (b : Fin 3) (i : Fin m) : Fin m ×ₗ Fin 3 := toLex (i, b)
  have injective (b : Fin 3) : Function.Injective (put b) :=
    fun _ _ same => congrArg (fun x => (ofLex x).1) same
  have exactSet : activeListVertices (starOriginalRows (m := m) c) =
      ((univ : Finset (Fin m)).image (put 0)) ∪ (univ.image (put c.succ)) := by
    ext v
    simp only [activeListVertices, mem_biUnion, mem_univ, true_and, List.mem_toFinset,
      mem_union, mem_image]
    constructor
    · rintro ⟨i, on⟩
      simp only [starOriginalRows, List.mem_cons, List.not_mem_nil, or_false] at on
      rcases on with rfl | rfl
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨i, by simp [put, starOriginalRows]⟩
  have apart : Disjoint ((univ : Finset (Fin m)).image (put 0)) (univ.image (put c.succ)) := by
    refine disjoint_left.mpr ?_
    rintro v onLeft onRight
    obtain ⟨i, _, rfl⟩ := mem_image.mp onLeft
    obtain ⟨j, _, same⟩ := mem_image.mp onRight
    exact Fin.succ_ne_zero _ (congrArg (fun x => (ofLex x).2) same)
  rw [exactSet, card_union_of_disjoint apart, card_image_of_injective _ (injective 0),
    card_image_of_injective _ (injective c.succ), card_univ, Fintype.card_fin]
  omega

/-- Any forest merger on the original two outer layers saves at most
one copy, whereas component refinement attains a savings of one copy
at each of the arbitrarily many centers. -/
theorem star_original_layer_forest_savings_bound (m : ℕ) (chosen : (Fin m ×ₗ Fin 3) → Finset (Fin 2))
    (forest : (pathIncidenceGraph (chosenLayerSupports chosen)).IsAcyclic) :
    4 * m ≤
      (activeListVertices (coalescedListFamilies (@starOriginalRows m) (forestMergeTags chosen))).card + 1 := by
  have bound := forestMergedListFamilies_activeVertices_card_add_bound (@starOriginalRows m) chosen forest
  change (∑ v, (occupiedLabelLayers (@starOriginalRows m) v).card) ≤
    (activeListVertices (coalescedListFamilies (@starOriginalRows m) (forestMergeTags chosen))).card + 1 at bound
  rw [sum_occupiedLabelLayers_card_eq] at bound
  simp only [starOriginalRows_active, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at bound
  omega


/-- All the nonempty rows in the component example survive the merges
with both bridge exclusions at every cutoff. -/
theorem star_refined_component_mergers_admissible (m : ℕ) (half : Bool) (k : ℕ) :
    localOrderAdmissible half k (coalescedListFamilies (@starRefinedRows m)
      (forestMergeTags starRefinedChoice)) := by
  refine forestMergedListFamilies_admissible starRefinedRows starRefinedChoice ?_ ?_
    (star_refined_component_mergers_count m).2.1
  · intro c i
    by_cases h : (ofLex c).1 = i
    · simpa [starRefinedRows, starOriginalRows, h] using
        (Fin.succ_ne_zero (ofLex c).2).symm
    · simp [starRefinedRows, h]
  · intro c
    have onlyRow {i : Fin m} {v : Fin m ×ₗ Fin 3} (on : v ∈ starRefinedRows c i) :
        (ofLex c).1 = i := by
      by_contra h
      simp [starRefinedRows, h] at on
    have impossible {s : ℕ} (b : Bridge (SourceAudit.BeforeIn (starRefinedRows c)) s) : False :=
      b.river_ne_arc 0 ((onlyRow b.riverStep.1).symm.trans (onlyRow (b.arcStep 0).1))
    cases half
    · intro s _
      exact ⟨impossible⟩
    · intro s _ b _
      exact impossible b


/-- Refinement and the shared-center identifications keep every
incidence of the two original rows at each center. -/
theorem star_refined_component_mergers_mass (m : ℕ) :
    (∑ i, (coalescedListFamilies (@starRefinedRows m) (forestMergeTags starRefinedChoice) i).length) = 4 * m := by
  unfold coalescedListFamilies
  rw [gluedListFamilies_mass]
  have each (c : Fin m ×ₗ Fin 2) : (∑ i, (starRefinedRows c i).length) = 2 := by
    simp [starRefinedRows, starOriginalRows, apply_ite List.length, sum_ite_eq]
  simp only [each, sum_const, smul_eq_mul, card_univ]
  change Fintype.card (Fin m × Fin 2) * 2 = _
  simp [Fintype.card_prod]
  omega

end OnlineReachabilityPreservers
