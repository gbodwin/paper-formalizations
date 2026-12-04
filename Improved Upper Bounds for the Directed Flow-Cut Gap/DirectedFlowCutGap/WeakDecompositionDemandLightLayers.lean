import DirectedFlowCutGap.WeakDecompositionDemandLightCount

/-! A bounded sequence of vertex labels can certify a light-arc count even
when there are cycles containing light arcs. Only the first `n` rows are needed
because every simple path has strictly fewer than `n` edges. -/

namespace DirectedFlowCutGap.ExactFlowCutGap

section

variable {n : ℕ}

private def incomingLightLabels (adj light : Fin n × Fin n → Bool)
    (previous : Vector ℤ n) (v : Fin n) : List ℤ :=
  (-(n : ℤ)) :: (List.finRange n).filterMap fun u =>
    if adj (u,v) then some (previous[u.val] + if light (u,v) then 1 else 0) else none

private def nextLightLabelRow (adj light : Fin n × Fin n → Bool)
    (previous : Vector ℤ n) : Vector ℤ n :=
  Vector.ofFn fun v => (incomingLightLabels adj light previous v).max (List.cons_ne_nil _ _)

/-- Compute the label row for one source at one walk length. A row is built
once as a vector before it is used to compute its successor. The source
starts at zero and the other cells start at `-n`. -/
def lightLabelRow (adj light : Fin n × Fin n → Bool) (s : Fin n) : ℕ → Vector ℤ n
  | 0 => Vector.ofFn fun v => if v = s then 0 else -(n : ℤ)
  | i + 1 => nextLightLabelRow adj light (lightLabelRow adj light s i)

@[simp] theorem lightLabelRow_source (adj light : Fin n × Fin n → Bool) (s : Fin n) :
    (lightLabelRow adj light s 0)[s.val] = 0 := by
  simp [lightLabelRow]

/-- Every actual-arc candidate is dominated by the computed next cell. -/
theorem lightLabelRow_step (adj light : Fin n × Fin n → Bool) (s : Fin n)
    (i : ℕ) (u v : Fin n) (edge : adj (u,v) = true) :
    (lightLabelRow adj light s i)[u.val] + (if light (u,v) then 1 else 0) ≤
      (lightLabelRow adj light s (i+1))[v.val] := by
  rw [lightLabelRow, nextLightLabelRow, Vector.getElem_ofFn]
  apply List.le_max_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_filterMap.mpr ⟨u, List.mem_finRange _, by simp [edge]⟩

private def lightLabelTargetsWithin (targets : List (Fin n)) (bound : ℕ) (row : Vector ℤ n) : Bool :=
  targets.all fun t => decide (row[t.val] ≤ (bound : ℤ))

private def checkLightRows (adj light : Fin n × Fin n → Bool)
    (targets : List (Fin n)) (bound : ℕ) : ℕ → Vector ℤ n → Bool
  | 0, row => lightLabelTargetsWithin targets bound row
  | remaining + 1, row =>
    lightLabelTargetsWithin targets bound row &&
      checkLightRows adj light targets bound remaining (nextLightLabelRow adj light row)

private theorem checkLightRows_spec (adj light : Fin n × Fin n → Bool) (s : Fin n)
    (targets : List (Fin n)) (bound remaining : ℕ) :
    ∀ i, checkLightRows adj light targets bound remaining (lightLabelRow adj light s i) = true ↔
      ∀ offset ≤ remaining, ∀ t ∈ targets, (lightLabelRow adj light s (i+offset))[t.val] ≤ (bound : ℤ) := by
  induction remaining with
  | zero =>
    intro i
    simp [checkLightRows, lightLabelTargetsWithin, List.all_eq_true]
  | succ remaining ih =>
    intro i
    change (lightLabelTargetsWithin targets bound (lightLabelRow adj light s i) &&
      checkLightRows adj light targets bound remaining (lightLabelRow adj light s (i+1))) = true ↔ _
    simp only [Bool.and_eq_true, lightLabelTargetsWithin, List.all_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨here, later⟩ offset fits t member
      cases offset with
      | zero => simpa using here t member
      | succ offset =>
        rw [show i + (offset + 1) = (i+1) + offset by omega]
        exact later offset (by omega) t member
    · intro h
      refine ⟨fun t member => ?_, fun offset fits t member => ?_⟩
      · simpa using h 0 (by omega) t member
      · rw [show (i+1) + offset = i+(offset+1) by omega]
        exact h (offset+1) (by omega) t member

/-- Check the first `n` rows for each source, passing the current row directly
to its successor. The supplied target lists specify which cells to inspect. -/
def lightLabelGuard (adj light : Fin n × Fin n → Bool)
    (targets : Fin n → List (Fin n)) (bound : ℕ) : Bool :=
  (List.finRange n).all fun s =>
    checkLightRows adj light (targets s) bound (n-1) (lightLabelRow adj light s 0)

theorem lightLabelGuard_spec (adj light : Fin n × Fin n → Bool)
    (targets : Fin n → List (Fin n)) (bound : ℕ) :
    lightLabelGuard adj light targets bound = true ↔
      ∀ s t, t ∈ targets s → ∀ i, i < n → (lightLabelRow adj light s i)[t.val] ≤ (bound : ℤ) := by
  simp only [lightLabelGuard, List.all_eq_true, List.mem_finRange, forall_const,
    checkLightRows_spec, Nat.zero_add]
  constructor
  · intro h s t member i hi
    exact h s i (by omega) t member
  · intro h s i hi t member
    exact h s t member i (by have := s.isLt; omega)

end

noncomputable section

open scoped NNReal ENNReal BigOperators
open WeakDecomposition
attribute [local instance] Classical.propDecidable

private theorem demand_light_count_le_layer_label {n : ℕ} {G : Digraph (Fin n)} {s t : Fin n}
    (p : SimplePath G s t) (w : Fin n × Fin n → ℝ≥0) (d : ℝ≥0)
    (label : ℕ → Fin n → ℤ) (start : 0 ≤ label 0 s)
    (step : ∀ i, i + 1 < n → ∀ e ∈ graphEdges G,
      label i e.1 ≤ label (i+1) e.2 ∧
        (0 < lightWeight G w d e → label i e.1 < label (i+1) e.2)) :
    ((p.edges.filter fun e => 0 < lightWeight G w d e).card : ℤ) ≤ label p.edgeLength t := by
  classical
  let indicator (e : Fin n × Fin n) : ℤ := if 0 < lightWeight G w d e then 1 else 0
  let pathLabel (i : Fin (p.edgeLength + 1)) : ℤ := label i (p.vertex i)
  have path_sum : (∑ i : Fin p.edgeLength, indicator (p.edgeAt i)) =
      ((p.edges.filter fun e => 0 < lightWeight G w d e).card : ℤ) := by
    rw [← Finset.sum_image (fun (i : Fin p.edgeLength) _ j _ h => p.edgeAt_injective h)]
    change (∑ e ∈ p.edges, indicator e) = _
    rw [show (∑ e ∈ p.edges, indicator e) =
      ∑ _e ∈ p.edges.filter (fun e => 0 < lightWeight G w d e), (1 : ℤ) from
        (Finset.sum_filter ..).symm]
    simp
  have length : p.edgeLength < n := by simpa using p.edgeLength_lt_card
  have local_step (i : Fin p.edgeLength) : indicator (p.edgeAt i) ≤
      pathLabel i.succ - pathLabel i.castSucc := by
    have valid := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt i.isLt) length
    have advance := step i valid (p.edgeAt i) ((mem_graphEdges G _).mpr (p.adjacent i))
    change indicator (p.edgeAt i) ≤ label (i+1) (p.edgeAt i).2 - label i (p.edgeAt i).1
    by_cases light : 0 < lightWeight G w d (p.edgeAt i)
    · simp only [indicator, light, ite_true]
      have inc := advance.2 light
      omega
    · simp only [indicator, light, ite_false]
      have flat := advance.1
      omega
  have bound : (∑ i : Fin p.edgeLength, indicator (p.edgeAt i)) ≤
      ∑ i : Fin p.edgeLength, (pathLabel i.succ - pathLabel i.castSucc) :=
    Finset.sum_le_sum fun i _ => local_step i
  rw [path_sum, Finset.sum_sub_distrib] at bound
  have head := Fin.sum_univ_succ pathLabel
  have tail := Fin.sum_univ_castSucc pathLabel
  have first : pathLabel 0 = label 0 s := by simp [pathLabel, p.source_eq]
  have last : pathLabel (Fin.last p.edgeLength) = label p.edgeLength t := by simp [pathLabel, p.target_eq]
  rw [first] at head
  rw [last] at tail
  exact bound.trans (by omega)

/-- Local transition bounds on the first `n` rows can replace the single
vertex-rank hypothesis. Rows are indexed by the original demand's source. -/
theorem edge_uniform_of_light_layers_at_scale {n k j : ℕ}
    (hn : 0 < n) (nk : n ≤ k) (jk : j ≤ k) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (label : Fin n → ℕ → Fin n → ℤ)
    (size : (j : ℝ≥0) * totalEdgeWeight G (fun e => min 1 (w e)) ≤ k)
    (start : ∀ s, 0 ≤ label s 0 s)
    (step :
      let d := originalLightCutoff k (efg n (totalEdgeWeight G w))
      ∀ s i, i + 1 < n → ∀ e ∈ graphEdges G,
        label s i e.1 ≤ label s (i+1) e.2 ∧
          (0 < lightWeight G (fun a => min 1 (w a)) d e → label s i e.1 < label s (i+1) e.2))
    (finish : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ i, i < n → label s i t ≤ (j : ℤ)) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 16 * α * (w e : ℝ) := by
  apply edge_uniform_of_demand_light_count_at_scale hn nk jk G w size
  dsimp only
  intro s t demand p
  have length : p.edgeLength < n := by simpa using p.edgeLength_lt_card
  exact_mod_cast (demand_light_count_le_layer_label p _ _ (label s) (start s) (step s)).trans
    (finish s t demand _ length)

private theorem lightLabelRow_dominate {n : ℕ} {G : Digraph (Fin n)}
    (w : Fin n × Fin n → ℝ≥0) (d : ℝ≥0) (adj light : Fin n × Fin n → Bool)
    (actual : ∀ e ∈ graphEdges G, adj e = true)
    (marked : ∀ e ∈ graphEdges G, 0 < lightWeight G w d e → light e = true)
    (s : Fin n) (i : ℕ) (e : Fin n × Fin n) (member : e ∈ graphEdges G) :
    (lightLabelRow adj light s i)[e.1.val] ≤ (lightLabelRow adj light s (i+1))[e.2.val] ∧
      (0 < lightWeight G w d e →
        (lightLabelRow adj light s i)[e.1.val] < (lightLabelRow adj light s (i+1))[e.2.val]) := by
  have bound := lightLabelRow_step adj light s i e.1 e.2 (actual e member)
  constructor
  · split at bound <;> omega
  · intro pos
    simp only [marked e member pos, ite_true] at bound
    omega

/-- A checked target cell bounds the number of positive light arcs on every
simple path for that source and target. -/
theorem lightCount_of_guard {n j : ℕ} {G : Digraph (Fin n)} {s t : Fin n}
    (p : SimplePath G s t) (w : Fin n × Fin n → ℝ≥0) (d : ℝ≥0)
    (adj light : Fin n × Fin n → Bool) (targets : Fin n → List (Fin n))
    (actual : ∀ e ∈ graphEdges G, adj e = true)
    (marked : ∀ e ∈ graphEdges G, 0 < lightWeight G w d e → light e = true)
    (listed : t ∈ targets s) (accepted : lightLabelGuard adj light targets j = true) :
    (p.edges.filter fun e => 0 < lightWeight G w d e).card ≤ j := by
  have length : p.edgeLength < n := by simpa using p.edgeLength_lt_card
  have counted := demand_light_count_le_layer_label p w d
    (fun i u => (lightLabelRow adj light s i)[u.val])
    (le_of_eq (lightLabelRow_source adj light s).symm)
    (fun i _ => lightLabelRow_dominate w d adj light actual marked s i)
  have checked := (lightLabelGuard_spec adj light targets j).mp accepted s t listed p.edgeLength length
  exact_mod_cast counted.trans checked

/-- The computed rows always satisfy the local transition bounds. Checking
the endpoints at all simple-path lengths suffices to use the original-budget
horizon. The bits are supplied for the corresponding graph and cutoff. -/
theorem edge_uniform_of_computed_light_layers_at_scale {n k j : ℕ}
    (hn : 0 < n) (nk : n ≤ k) (jk : j ≤ k) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (adj light : Fin n × Fin n → Bool)
    (size : (j : ℝ≥0) * totalEdgeWeight G (fun e => min 1 (w e)) ≤ k)
    (actual : ∀ e ∈ graphEdges G, adj e = true)
    (marked :
      let d := originalLightCutoff k (efg n (totalEdgeWeight G w))
      ∀ e ∈ graphEdges G, 0 < lightWeight G (fun a => min 1 (w a)) d e → light e = true)
    (finish : ∀ s t, (s,t) ∈ edgeThresholdDemands G w →
      ∀ i, i < n → (lightLabelRow adj light s i)[t.val] ≤ (j : ℤ)) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 16 * α * (w e : ℝ) := by
  apply edge_uniform_of_light_layers_at_scale hn nk jk G w
    (fun s i t => (lightLabelRow adj light s i)[t.val]) size ?_ ?_ finish
  · intro s
    exact le_of_eq (lightLabelRow_source adj light s).symm
  · dsimp only
    intro s i _ e member
    exact lightLabelRow_dominate _ _ adj light actual (by exact marked) s i e member

/-- Acceptance of the computed row test suffices when the supplied targets
cover the original threshold demands. Extra arcs, marks or demands may make
the test stricter while preserving soundness. -/
theorem edge_uniform_of_checked_light_layers_at_scale {n k j : ℕ}
    (hn : 0 < n) (nk : n ≤ k) (jk : j ≤ k) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (adj light : Fin n × Fin n → Bool)
    (targets : Fin n → List (Fin n))
    (size : (j : ℝ≥0) * totalEdgeWeight G (fun e => min 1 (w e)) ≤ k)
    (actual : ∀ e ∈ graphEdges G, adj e = true)
    (marked :
      let d := originalLightCutoff k (efg n (totalEdgeWeight G w))
      ∀ e ∈ graphEdges G, 0 < lightWeight G (fun a => min 1 (w a)) d e → light e = true)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands G w → t ∈ targets s)
    (accepts : lightLabelGuard adj light targets j = true) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0 < T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 16 * α * (w e : ℝ) :=
  edge_uniform_of_computed_light_layers_at_scale hn nk jk G w adj light size actual marked
    (fun s t demand => (lightLabelGuard_spec adj light targets j).mp accepts s t (covers s t demand))

end

end DirectedFlowCutGap.ExactFlowCutGap
