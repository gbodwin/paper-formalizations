import DirectedFlowCutGap.BinaryFractionalWalkOracle

/-! Vertex rows that bound the accumulated weights of finite walks. The
supplied lower label also serves as the default for a vertex with no incoming
arc. Every edge gives a step inequality for any choice of that label. -/

namespace DirectedFlowCutGap.BoundedWalkLabels

variable {n : ℕ} {α : Type*} [LinearOrder α] [Zero α] [Add α]

private def incoming (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (bottom : α) (row : Vector α n) (v : Fin n) : List α :=
  bottom :: (List.finRange n).filterMap fun u =>
    if adj (u,v) then some (row[u.val] + w (u,v)) else none

private def advance (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (bottom : α) (row : Vector α n) : Vector α n :=
  Vector.ofFn fun v => (incoming adj w bottom row v).max (List.cons_ne_nil _ _)

/-- One row of upper labels for the given source and exact walk length. -/
def labels (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) (bottom : α) (s : Fin n) : ℕ → Vector α n
  | 0 => Vector.ofFn fun v => if v = s then 0 else bottom
  | i+1 => advance adj w bottom (labels adj w bottom s i)

@[simp] theorem labels_source (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) (bottom : α) (s : Fin n) :
    (labels adj w bottom s 0)[s.val] = 0 := by
  simp [labels]

theorem labels_step (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (bottom : α) (s u v : Fin n) (i : ℕ) (edge : adj (u,v) = true) :
    (labels adj w bottom s i)[u.val] + w (u,v) ≤ (labels adj w bottom s (i+1))[v.val] := by
  rw [labels, advance, Vector.getElem_ofFn]
  apply List.le_max_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_filterMap.mpr ⟨u, List.mem_finRange _, by simp [edge]⟩

private def rowWithin (targets : List (Fin n)) (budget : α) (row : Vector α n) : Bool :=
  targets.all fun t => decide (row[t.val] ≤ budget)

private def rowsWithin (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (targets : List (Fin n)) (bottom budget : α) : ℕ → Vector α n → Bool
  | 0, row => rowWithin targets budget row
  | remaining+1, row =>
    rowWithin targets budget row && rowsWithin adj w targets bottom budget remaining (advance adj w bottom row)

private theorem rowsWithin_spec (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) (bottom : α) (s : Fin n)
    (targets : List (Fin n)) (budget : α) (remaining : ℕ) :
    ∀ i, rowsWithin adj w targets bottom budget remaining (labels adj w bottom s i) = true ↔
      ∀ offset ≤ remaining, ∀ t ∈ targets, (labels adj w bottom s (i+offset))[t.val] ≤ budget := by
  induction remaining with
  | zero =>
    intro i
    simp [rowsWithin, rowWithin, List.all_eq_true]
  | succ remaining ih =>
    intro i
    change (rowWithin targets budget (labels adj w bottom s i) &&
      rowsWithin adj w targets bottom budget remaining (labels adj w bottom s (i+1))) = true ↔ _
    simp only [Bool.and_eq_true, rowWithin, List.all_eq_true, decide_eq_true_eq, ih]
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

/-- Check accumulated lengths at all designated targets and at each
walk length below the vertex count. -/
def accepts (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (targets : Fin n → List (Fin n)) (bottom budget : α) : Bool :=
  (List.finRange n).all fun s =>
    rowsWithin adj w (targets s) bottom budget (n-1) (labels adj w bottom s 0)

theorem accepts_spec (adj : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (targets : Fin n → List (Fin n)) (bottom budget : α) :
    accepts adj w targets bottom budget = true ↔
      ∀ s t, t ∈ targets s → ∀ i, i < n → (labels adj w bottom s i)[t.val] ≤ budget := by
  simp only [accepts, List.all_eq_true, List.mem_finRange, forall_const,
    rowsWithin_spec, Nat.zero_add]
  constructor
  · intro h s t member i hi
    exact h s i (by omega) t member
  · intro h s i hi t member
    exact h s t member i (by have := s.isLt; omega)

end DirectedFlowCutGap.BoundedWalkLabels
