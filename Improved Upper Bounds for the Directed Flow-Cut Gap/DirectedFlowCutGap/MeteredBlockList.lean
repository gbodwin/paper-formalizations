import Mathlib.Data.List.Basic

/-! Run one measured optional preparation at a time in order. -/
namespace DirectedFlowCutGap.MeteredBlockList

def collect {ι A : Type} (step : ι → Option A × Nat) : List ι → Option (List A) × Nat
  | [] => (some [],3)
  | i :: rest =>
    let reached := step i
    match reached.1 with
    | none => (none,reached.2+4)
    | some row =>
      let remaining := collect step rest
      (remaining.1.map (row :: ·),reached.2+remaining.2+4)

theorem collect_spec {ι A : Type} (step : ι → Option A × Nat)
    (item : ι → A) (passes : ι → Bool) (cap : Nat)
    (wellFormed : ∀ i, (step i).1 = (if passes i then some (item i) else none) ∧ (step i).2 ≤ cap)
    (rows : List ι) :
    (collect step rows).1 = (if rows.all passes then some (rows.map item) else none) ∧
      (collect step rows).2 ≤ rows.length*(cap+4)+3 := by
  induction rows with
  | nil => simp [collect]
  | cons i rest ih =>
    have reached := wellFormed i
    unfold collect
    dsimp only
    rw [reached.1]
    cases fits : passes i with
    | false =>
      simp only [fits, Bool.false_eq_true, ite_false, List.all_cons, Bool.false_and, true_and]
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    | true =>
      simp only [fits, ite_true, List.all_cons, Bool.true_and, List.map_cons, ih.1]
      constructor
      · cases rest.all passes <;> simp
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

end DirectedFlowCutGap.MeteredBlockList
