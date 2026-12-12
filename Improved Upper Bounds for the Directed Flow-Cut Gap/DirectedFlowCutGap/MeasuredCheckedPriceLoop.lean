import DirectedFlowCutGap.MeasuredCheckedPriceRows

/-! A retained binary row replaces the growing price function at
each reached round. The new accounting keeps the old fees separately. -/
namespace DirectedFlowCutGap.MeasuredCheckedPriceLoop

open scoped NNRat
open RationalExactEdgeOracle (Edge)
open BinaryEdgeFamilyArithmetic (Row Fits)
open MeasuredCheckedPriceRows
open RationalWeakFamily (History factorRate penalizedCosts)
open RationalCheckedCorridorOracle (loopWithValidation)

abbrev Step (n : ℕ) := (Edge n → ℚ≥0) → (Finset (Edge n) × ℕ) × Bool

structure Result (n : ℕ) where
  state : Option (Row n × List (Finset (Edge n)))
  fees : ℕ
  priceWork : ℕ

def loop {n : ℕ} (w g : Row n) (b : ℕ) (next : Step n) : ℕ → Result n
  | 0 => ⟨some (initial n,[]),0,n*n+2⟩
  | t+1 =>
    let prior := loop w g b next t
    match prior.state with
    | none => prior
    | some (prices,cuts) =>
      let quoted := query w prices b
      let checked := next (observe quoted.1)
      let fees := prior.fees+checked.1.2
      let spent := prior.priceWork+quoted.2+3
      if checked.2 then
        let updated := update prices g checked.1.1
        ⟨some (updated.1,checked.1.1::cuts),fees,spent+updated.2+2⟩
      else ⟨none,fees,spent⟩

def view {n : ℕ} (result : Result n) : Option (History (Edge n)) × ℕ :=
  (result.state.map (fun state => ⟨observe state.1,state.2⟩),result.fees)

private theorem updated {n : ℕ} (x w : Row n) (N b : ℕ) (X : Finset (Edge n)) :
    observe (update x (gains w N b).1 X).1 =
      fun e => observe x e * (if e ∈ X then
        1+factorRate N b/(max ((N : ℚ≥0)⁻¹) (observe w e) * (b : ℚ≥0)) else 1) := by
  funext e
  rw [update_value,gains_value]

theorem loop_value {n : ℕ} (w : Row n) (N b : ℕ) (next : Step n) (t : ℕ) :
    view (loop w (gains w N b).1 b next t) =
      loopWithValidation (fun e => max ((N : ℚ≥0)⁻¹) (observe w e)) b (factorRate N b)
        (next ∘ penalizedCosts (observe w) b) t := by
  induction t with
  | zero => simp only [loop,view,loopWithValidation,Option.map_some,initial_value]
  | succ t ih =>
    rw [loopWithValidation,← ih,loop]
    cases prior : loop w (gains w N b).1 b next t with
    | mk state fees work =>
      cases state with
      | none => rfl
      | some pair =>
        obtain ⟨prices,cuts⟩ := pair
        simp only [view,Option.map_some,query_value,Function.comp_apply]
        split
        · simp only [Option.map_some,updated]
        · rfl

def perRound {R : Type*} [Semiring R] (n B T : R) : R :=
  queryBudget n (B+T*gainWidth B)+3+updateBudget n (T*gainWidth B)+2

def priceBudget {R : Type*} [Semiring R] (n B T : R) : R := n*n+2+T*perRound n B T

theorem loop_paid {n B T b : ℕ} {w g : Row n} (fields : Fits w B)
    (gain : Fits g (gainWidth B)) (factor : b.size ≤ B) (next : Step n) (t : ℕ)
    (within : t ≤ T) :
    let result := loop w g b next t
    result.priceWork ≤ n*n+2+t*perRound n B T ∧
      ∀ state, result.state = some state → Fits state.1 (t*gainWidth B) := by
  induction t with
  | zero =>
    simp only [loop,Nat.zero_mul,Nat.add_zero,le_refl,true_and,Option.some.injEq]
    rintro _ rfl
    exact initial_fit n
  | succ t ih =>
    obtain ⟨paid,stored⟩ := ih (by omega)
    let prior := loop w g b next t
    have prev : prior.priceWork ≤ n*n+2+t*perRound n B T := paid
    have word : t*gainWidth B ≤ T*gainWidth B :=
      Nat.mul_le_mul_right _ (Nat.le_of_succ_le within)
    have room : t*gainWidth B+gainWidth B ≤ T*gainWidth B := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ within
    rw [loop]
    rw [show loop w g b next t = prior from rfl]
    cases found : prior.state with
    | none =>
      simp only [found,reduceCtorEq,false_implies]
      exact ⟨prev.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ t)) _),fun _ => trivial⟩
    | some state =>
      obtain ⟨prices,cuts⟩ := state
      have current : Fits prices (t*gainWidth B) := stored (prices,cuts) found
      have quote := (query_paid (fields.mono (Nat.le_add_right B (T*gainWidth B)))
        (current.mono (word.trans (Nat.le_add_left _ B)))
        (factor.trans (Nat.le_add_right B _))).2
      have advance (X : Finset (Edge n)) :
          (update prices g X).2 ≤ updateBudget n (T*gainWidth B) := by
        refine (update_paid current gain X).2.trans ?_
        unfold updateBudget BinaryRawRational.budget
        gcongr
      simp only [Nat.succ_mul]
      split
      · constructor
        · exact (Nat.add_le_add_right (Nat.add_le_add
            (Nat.add_le_add_right (Nat.add_le_add prev quote) 3) (advance _)) 2).trans_eq
            (by unfold perRound; omega)
        · intro entry eq
          cases Option.some.inj eq
          exact (update_paid current gain _).1
      · constructor
        · unfold perRound at *
          dsimp only
          omega
        · intro entry eq
          cases eq

end DirectedFlowCutGap.MeasuredCheckedPriceLoop
