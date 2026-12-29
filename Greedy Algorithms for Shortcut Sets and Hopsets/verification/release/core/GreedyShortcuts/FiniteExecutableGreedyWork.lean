import GreedyShortcuts.FiniteExecutableGreedy

/-! The charged selector evaluates each candidate score once and keeps
the score of its winner. It preserves the original first-minimum rule. -/

namespace GreedyShortcuts.FiniteExecutableGreedy

variable {α : Type*}

def scanWithWork (score : α → ℕ) : List α → Option (α × ℕ) × ℕ
  | [] => (none, 0)
  | a::tail =>
    let scanned := scanWithWork score tail
    let aScore := score a
    let best := match scanned.1 with
      | none => (a, aScore)
      | some (b, bScore) => if aScore ≤ bScore then (a, aScore) else (b, bScore)
    (some best, scanned.2 + 1)

theorem scanWithWork_value (score : α → ℕ) (choices : List α) :
    (scanWithWork score choices).1 = (select score choices).map (fun a => (a, score a)) := by
  induction choices with
  | nil => rfl
  | cons a tail ih =>
    simp only [scanWithWork, select, ih]
    cases h : select score tail with
    | none => rfl
    | some b => by_cases hle : score a ≤ score b <;> simp [hle]

theorem scanWithWork_calls (score : α → ℕ) (choices : List α) :
    (scanWithWork score choices).2 = choices.length := by
  induction choices with
  | nil => rfl
  | cons a tail ih => simp [scanWithWork, ih]

theorem select_congr_on (f g : α → ℕ) (choices : List α)
    (scores : ∀ a ∈ choices, f a = g a) : select f choices = select g choices := by
  induction choices with
  | nil => rfl
  | cons a tail ih =>
    have hTail := ih (fun b hb => scores b (List.mem_cons_of_mem _ hb))
    have ha := scores a List.mem_cons_self
    cases h : select f tail with
    | none => simp [select, h, ← hTail]
    | some b =>
      have hb := scores b (List.mem_cons_of_mem _ (select_spec f tail h).1)
      simp [select, h, ← hTail, ha, hb]

structure WorkResult (α : Type*) where
  edges : Finset α
  scoreCalls : ℕ
  stopCalls : ℕ
  activeSteps : ℕ

variable [DecidableEq α]

def runWithWork (choices : List α) (score : Finset α → ℕ)
    (stopped : Finset α → Bool) : ℕ → Finset α → WorkResult α
  | 0, H => ⟨H, 0, 0, 0⟩
  | fuel+1, H =>
    if stopped H then ⟨H, 0, 1, 0⟩ else
      let scanned := scanWithWork (fun e => score (insert e H)) choices
      let next := match scanned.1 with
        | none => H
        | some (e, _) => insert e H
      let rest := runWithWork choices score stopped fuel next
      ⟨rest.edges, rest.scoreCalls + scanned.2, rest.stopCalls + 1, rest.activeSteps + 1⟩

theorem runWithWork_edges (choices : List α) (score : Finset α → ℕ)
    (stopped : Finset α → Bool) (fuel : ℕ) (H : Finset α) :
    (runWithWork choices score stopped fuel H).edges = runUntil choices score stopped fuel H := by
  induction fuel generalizing H with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : stopped H = true
    · simp [runWithWork, runUntil, h]
    · simp only [runWithWork, runUntil, h, scanWithWork_value, step]
      cases hc : select (fun e => score (insert e H)) choices <;> simpa using ih _

theorem runWithWork_calls (choices : List α) (score : Finset α → ℕ)
    (stopped : Finset α → Bool) (fuel : ℕ) (H : Finset α) :
    let result := runWithWork choices score stopped fuel H
    result.scoreCalls = result.activeSteps * choices.length ∧
      result.activeSteps ≤ fuel ∧ result.stopCalls ≤ fuel := by
  induction fuel generalizing H with
  | zero => simp [runWithWork]
  | succ fuel ih =>
    by_cases h : stopped H = true
    · simp [runWithWork, h]
    · simp only [runWithWork, h, scanWithWork_calls]
      let next := match (scanWithWork (fun e => score (insert e H)) choices).1 with
        | none => H
        | some (e, _) => insert e H
      obtain ⟨hScore, hActive, hStop⟩ := ih next
      change ((runWithWork choices score stopped fuel next).scoreCalls + choices.length =
          ((runWithWork choices score stopped fuel next).activeSteps+1)*choices.length) ∧ _ ∧ _
      exact ⟨by rw [hScore, Nat.add_mul, Nat.one_mul], Nat.succ_le_succ hActive, Nat.succ_le_succ hStop⟩

theorem runWithWork_stopCalls_le (choices : List α) (score : Finset α → ℕ)
    (stopped : Finset α → Bool) (fuel : ℕ) (H : Finset α) :
    let result := runWithWork choices score stopped fuel H
    result.stopCalls ≤ result.activeSteps+1 := by
  induction fuel generalizing H with
  | zero => simp [runWithWork]
  | succ fuel ih =>
    by_cases h : stopped H = true
    · simp [runWithWork, h]
    · simp only [runWithWork, h]
      exact Nat.add_le_add_right (ih _) 1

theorem runWithWork_card {A : FiniteThresholdGreedy.System α} {choices : List α}
    {score : Finset α → ℕ} {stopped : Finset α → Bool} (F : Represents A choices score stopped)
    (fuel : ℕ) (H : Finset α) (hLegal : H ⊆ A.candidates) :
    let result := runWithWork choices score stopped fuel H
    result.edges.card = H.card+result.activeSteps := by
  induction fuel generalizing H with
  | zero => simp [runWithWork]
  | succ fuel ih =>
    by_cases h : stopped H = true
    · simp [runWithWork, h]
    · let next := match (scanWithWork (fun e => score (insert e H)) choices).1 with
        | none => H
        | some (e, _) => insert e H
      have up : next = step choices score stopped H := by
        simp only [next, scanWithWork_value, step, h]
        cases select (fun e => score (insert e H)) choices <;> rfl
      have hActive : ¬ A.stopped H := fun hs => h ((F.stopped_iff H hLegal).mpr hs)
      have newCard : next.card = H.card+1 := up ▸ F.step_card_active H hLegal hActive
      have hNext : next ⊆ A.candidates := up ▸ F.step_legal H hLegal
      simp only [runWithWork, h]
      let rest := runWithWork choices score stopped fuel next
      change rest.edges.card = H.card+(rest.activeSteps+1)
      have hRest := ih next hNext
      change rest.edges.card = next.card+rest.activeSteps at hRest
      omega

/-- Equal scores and stopping tests on legal states preserve the full
deterministic trace when the candidate enumeration is the same. -/
theorem run_eq_of_representations {A : FiniteThresholdGreedy.System α} {choices : List α}
    {f g : Finset α → ℕ} {stopF stopG : Finset α → Bool}
    (F : Represents A choices f stopF) (G : Represents A choices g stopG) (fuel : ℕ) :
    run choices f stopF fuel = run choices g stopG fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    let H := run choices f stopF fuel
    have hLegal : H ⊆ A.candidates := F.run_legal fuel
    have hStop : stopF H = stopG H := Bool.eq_iff_iff.mpr
      ((F.stopped_iff H hLegal).trans (G.stopped_iff H hLegal).symm)
    have hSelect := select_congr_on (fun e => f (insert e H)) (fun e => g (insert e H)) choices
      (fun e he =>
        let h := Finset.insert_subset ((F.choices_iff e).mp he) hLegal
        (F.score_eq _ h).trans (G.score_eq _ h).symm)
    rw [run, run, ← ih]
    change step choices f stopF H = step choices g stopG H
    simp only [step, hStop, hSelect]

end GreedyShortcuts.FiniteExecutableGreedy
