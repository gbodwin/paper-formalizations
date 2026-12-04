import DirectedFlowCutGap.BinaryLightPriceUpdate
import DirectedFlowCutGap.RationalWeakFamily

namespace DirectedFlowCutGap.BinaryLightPriceHistory

open scoped NNRat
open BinaryRational (Fraction StoredBounded decode one)
open EncodedRoundingInput (arrayBound tabulate tabulate_bound tabulate_get)

abbrev Row (n : ℕ) := Vector Fraction n

variable {n : ℕ}

def prepare (weights : Row n) (rate step : Fraction) : Row n × ℕ :=
  tabulate fun i => BinaryLightPriceUpdate.multiplier weights[i.val] rate step

theorem prepare_value (weights : Row n) (rate step : Fraction) (i : Fin n) :
    (decode (prepare weights rate step).1[i.val]).value =
      1 + (decode step).value / ((decode weights[i.val]).value * (decode rate).value) := by
  rw [prepare, tabulate_get, BinaryLightPriceUpdate.multiplier_value]

def prepareBound (n width : ℕ) : ℕ :=
  n * (2048 * (width+1)^2 + 2048 * (2*width+2)^2 + 2048 * (3*width+3)^2 + 4) +
    arrayBound n

theorem prepare_bounds (weights : Row n) (rate step : Fraction) {width : ℕ}
    (w : ∀ i : Fin n, StoredBounded weights[i.val] width)
    (r : StoredBounded rate width) (s : StoredBounded step width) :
    (∀ i : Fin n, StoredBounded (prepare weights rate step).1[i.val] (3*width+5)) ∧
      (prepare weights rate step).2 ≤ prepareBound n width := by
  constructor
  · intro i
    rw [prepare, tabulate_get]
    exact (BinaryLightPriceUpdate.multiplier_bounds _ _ _ (w i) r s).1
  · exact tabulate_bound _ _
      (fun i => (BinaryLightPriceUpdate.multiplier_bounds _ _ _ (w i) r s).2)

def update (prices factors : Row n) (cut : Finset (Fin n)) : Row n × ℕ :=
  tabulate fun i => BinaryLightPriceUpdate.update prices[i.val] factors[i.val] (decide (i ∈ cut))

theorem update_value (prices factors : Row n) (cut : Finset (Fin n)) (i : Fin n) :
    (decode (update prices factors cut).1[i.val]).value =
      (decode prices[i.val]).value * (if i ∈ cut then (decode factors[i.val]).value else 1) := by
  rw [update, tabulate_get, BinaryLightPriceUpdate.update_value]
  by_cases yes : i ∈ cut <;> simp [yes]

def updateBound (n priceWidth factorWidth : ℕ) : ℕ :=
  n * (2048 * (max priceWidth factorWidth+1)^2 + 2) + arrayBound n

theorem update_bounds (prices factors : Row n) (cut : Finset (Fin n)) {p f : ℕ}
    (hp : ∀ i : Fin n, StoredBounded prices[i.val] p)
    (hf : ∀ i : Fin n, StoredBounded factors[i.val] f) :
    (∀ i : Fin n, StoredBounded (update prices factors cut).1[i.val] (p+f+1)) ∧
      (update prices factors cut).2 ≤ updateBound n p f := by
  constructor
  · intro i
    rw [update, tabulate_get]
    exact (BinaryLightPriceUpdate.update_bounds _ _ _ (hp i) (hf i)).1
  · exact tabulate_bound _ _ (fun i => (BinaryLightPriceUpdate.update_bounds _ _ _ (hp i) (hf i)).2)

structure History (n : ℕ) where
  prices : Row n
  cuts : List (Finset (Fin n))
  work : ℕ

def run (factors : Row n) (oracle : (Fin n → ℚ≥0) → Finset (Fin n)) : ℕ → History n
  | 0 =>
    let initial := tabulate (fun _ : Fin n => (one, 1))
    ⟨initial.1, [], initial.2⟩
  | t+1 =>
    let prior := run factors oracle t
    let cut := oracle fun i => (decode prior.prices[i.val]).value
    let next := update prior.prices factors cut
    ⟨next.1, cut :: prior.cuts, prior.work + next.2 + 2⟩

theorem run_refines (factors : Row n) (weights : Fin n → ℚ≥0) (rate step : ℚ≥0)
    (oracle : (Fin n → ℚ≥0) → Finset (Fin n))
    (hf : ∀ i : Fin n, (decode factors[i.val]).value = 1 + step / (weights i * rate)) (t : ℕ) :
    (∀ i : Fin n, (decode (run factors oracle t).prices[i.val]).value =
      (RationalWeakFamily.run weights rate step oracle t).costs i) ∧
    (run factors oracle t).cuts = (RationalWeakFamily.run weights rate step oracle t).cuts := by
  induction t with
  | zero =>
    constructor
    · intro i
      simp [run, RationalWeakFamily.run]
    · rfl
  | succ t ih =>
    obtain ⟨prices, cuts⟩ := ih
    have same : (fun i : Fin n => (decode (run factors oracle t).prices[i.val]).value) =
        (RationalWeakFamily.run weights rate step oracle t).costs := funext prices
    constructor
    · intro i
      simp [run, RationalWeakFamily.run, update_value, prices, hf]
    · simp [run, RationalWeakFamily.run, same, cuts]

def priceWidth (rounds factorWidth : ℕ) : ℕ :=
  1 + rounds * (factorWidth+1)

theorem updateBound_mono (n factorWidth : ℕ) {a b : ℕ} (h : a ≤ b) :
    updateBound n a factorWidth ≤ updateBound n b factorWidth := by
  unfold updateBound
  gcongr

theorem run_bounds (factors : Row n) (oracle : (Fin n → ℚ≥0) → Finset (Fin n))
    {f : ℕ} (hf : ∀ i : Fin n, StoredBounded factors[i.val] f) (t : ℕ) :
    (∀ i : Fin n, StoredBounded (run factors oracle t).prices[i.val] (priceWidth t f)) ∧
      (run factors oracle t).work ≤ n + arrayBound n + t*(updateBound n (priceWidth t f) f + 2) := by
  induction t with
  | zero =>
    constructor
    · intro i
      simp only [run, priceWidth, Nat.zero_mul, Nat.add_zero, tabulate_get]
      exact ⟨le_rfl, le_rfl⟩
    · simpa [run] using (tabulate_bound (fun _ : Fin n => (one, 1)) 1 (fun _ => le_rfl))
  | succ t ih =>
    let prior := run factors oracle t
    let cut := oracle fun i => (decode prior.prices[i.val]).value
    obtain ⟨stored, spent⟩ := ih
    obtain ⟨nextStored, nextSpent⟩ := update_bounds prior.prices factors cut stored hf
    have hWidth : priceWidth t f + f + 1 = priceWidth (t+1) f := by
      simp only [priceWidth, Nat.add_mul, Nat.one_mul]
      omega
    have priceStep : priceWidth t f ≤ priceWidth (t+1) f := by omega
    have budgetStep := updateBound_mono n f priceStep
    constructor
    · intro i
      change StoredBounded (update prior.prices factors cut).1[i.val] (priceWidth (t+1) f)
      rw [← hWidth]
      exact nextStored i
    · change prior.work + (update prior.prices factors cut).2 + 2 ≤ _
      calc
        _ ≤ n + arrayBound n + t*(updateBound n (priceWidth t f) f + 2) +
              (updateBound n (priceWidth t f) f + 2) := by
          exact (Nat.add_le_add_right (Nat.add_le_add spent nextSpent) 2).trans_eq (by omega)
        _ = n + arrayBound n + (t+1)*(updateBound n (priceWidth t f) f + 2) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        _ ≤ _ := Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right budgetStep 2)) _

/-- Materialize the binary multipliers once and accumulate the price arithmetic and
row-copy charges. The chosen cut remains supplied by the caller's oracle. -/
def build (weights : Row n) (rate step : Fraction)
    (oracle : (Fin n → ℚ≥0) → Finset (Fin n)) (rounds : ℕ) : History n :=
  let factors := prepare weights rate step
  let history := run factors.1 oracle rounds
  {history with work := factors.2 + history.work}

theorem build_refines (weights : Row n) (rate step : Fraction)
    (oracle : (Fin n → ℚ≥0) → Finset (Fin n)) (rounds : ℕ) :
    let history := build weights rate step oracle rounds
    let reference := RationalWeakFamily.run (fun i : Fin n => (decode weights[i.val]).value)
      (decode rate).value (decode step).value oracle rounds
    (∀ i : Fin n, (decode history.prices[i.val]).value = reference.costs i) ∧
      history.cuts = reference.cuts :=
  run_refines _ _ _ _ oracle (prepare_value weights rate step) rounds

theorem build_bounds (weights : Row n) (rate step : Fraction)
    (oracle : (Fin n → ℚ≥0) → Finset (Fin n)) (rounds : ℕ) {width : ℕ}
    (w : ∀ i : Fin n, StoredBounded weights[i.val] width)
    (r : StoredBounded rate width) (s : StoredBounded step width) :
    let factorWidth := 3*width+5
    (∀ i : Fin n, StoredBounded (build weights rate step oracle rounds).prices[i.val]
      (priceWidth rounds factorWidth)) ∧
    (build weights rate step oracle rounds).work ≤
      prepareBound n width + (n + arrayBound n +
        rounds*(updateBound n (priceWidth rounds factorWidth) factorWidth + 2)) := by
  obtain ⟨factorsFit, preparation⟩ := prepare_bounds weights rate step w r s
  obtain ⟨pricesFit, updates⟩ := run_bounds _ oracle factorsFit rounds
  exact ⟨pricesFit, Nat.add_le_add preparation updates⟩

end DirectedFlowCutGap.BinaryLightPriceHistory
