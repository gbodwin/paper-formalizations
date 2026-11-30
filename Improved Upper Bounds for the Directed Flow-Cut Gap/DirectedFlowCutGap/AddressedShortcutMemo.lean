import DirectedFlowCutGap.AddressedShortcutRows

/-! A saved closure is reusable when both its adjacency and its removal
mask coincide with the next input. Reuse preserves the entire recorded
result and does not depend on the client's choice of closure implementation. -/
namespace DirectedFlowCutGap.AddressedShortcutMemo

open EncodedShortcutReachability (Input)
open RetainedGridState (PairFlags)

abbrev Closed (m : ℕ) := PairFlags m × ℕ

structure Entry (m : ℕ) where
  source : Input m
  closed : Closed m

private theorem input_equal {m : ℕ} {a b : Input m}
    (adjacency : a.adjacency = b.adjacency) (removed : a.removed = b.removed) : a = b := by
  cases a
  cases b
  congr

def step {m : ℕ} (close : Input m → Closed m) (cached : Option (Entry m)) (input : Input m) :
    Closed m × Entry m :=
  match cached with
  | none =>
    let result := close input
    (result, ⟨input, result⟩)
  | some prior =>
    if prior.source.adjacency = input.adjacency ∧ prior.source.removed = input.removed then
      (prior.closed, prior)
    else
      let result := close input
      (result, ⟨input, result⟩)

theorem step_exact {m : ℕ} (close : Input m → Closed m) (cached : Option (Entry m)) (input : Input m)
    (valid : ∀ prior, cached = some prior → prior.closed = close prior.source) :
    (step close cached input).1 = close input ∧
      (step close cached input).2.closed = close (step close cached input).2.source := by
  cases cached with
  | none => exact ⟨rfl, rfl⟩
  | some prior =>
    by_cases matched : prior.source.adjacency = input.adjacency ∧ prior.source.removed = input.removed
    · simp only [step, ite_eq_left matched]
      have priorResult := valid prior rfl
      exact ⟨priorResult.trans (congrArg close (input_equal matched.1 matched.2)), priorResult⟩
    · simp [step, matched]

private def collect {m : ℕ} (close : Input m → Closed m) :
    Option (Entry m) → List (Input m) → List (Closed m)
  | _, [] => []
  | cached, input :: rest =>
    let result := step close cached input
    result.1 :: collect close (some result.2) rest

private theorem collect_exact {m : ℕ} (close : Input m → Closed m) (cached : Option (Entry m))
    (inputs : List (Input m)) (valid : ∀ prior, cached = some prior → prior.closed = close prior.source) :
    collect close cached inputs = inputs.map close := by
  induction inputs generalizing cached with
  | nil => rfl
  | cons input rest ih =>
    let result := step close cached input
    obtain ⟨observed, remembered⟩ := step_exact close cached input valid
    have next : ∀ prior, some result.2 = some prior → prior.closed = close prior.source := by
      intro prior equal
      obtain rfl := Option.some.inj equal
      exact remembered
    change result.1 :: collect close (some result.2) rest = close input :: rest.map close
    exact congrArg₂ List.cons observed (ih _ next)

def run {m : ℕ} (close : Input m → Closed m) (inputs : List (Input m)) : List (Closed m) :=
  collect close none inputs

theorem run_exact {m : ℕ} (close : Input m → Closed m) (inputs : List (Input m)) :
    run close inputs = inputs.map close :=
  collect_exact close none inputs (fun _ h => by cases h)

end DirectedFlowCutGap.AddressedShortcutMemo
