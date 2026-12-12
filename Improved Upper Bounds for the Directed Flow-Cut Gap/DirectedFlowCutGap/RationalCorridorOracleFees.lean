import DirectedFlowCutGap.RationalQuadraticCorridorFamily

/-! Keep the exact rational cut history and the accumulated fees returned
by a supplied priced-cut oracle. The fee budget covers the oracle calls. -/
namespace DirectedFlowCutGap.RationalCorridorOracleFees

open scoped NNReal NNRat
open RationalWeakFamily (History factorRounds factorRate penalizedCosts run runEdgeWithFactor)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalTunableEdgeFamily (processed)
open RationalQuadraticCorridorGuard (corridorAdjacency)

private def loop {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) : ℕ → History E × ℕ
  | 0 => (⟨fun _ => 1,[]⟩,0)
  | t+1 =>
    let previous := loop w factor rate oracle t
    let next := oracle previous.1.costs
    let costs := fun e => previous.1.costs e * (if e ∈ next.1 then 1+rate/(w e*factor) else 1)
    (⟨costs,next.1::previous.1.cuts⟩,previous.2+next.2)

private theorem loop_value {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) (t : ℕ) :
    (loop w factor rate oracle t).1 = run w factor rate (fun c => (oracle c).1) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [loop,run,ih]

private theorem loop_paid {E : Type} [DecidableEq E] (w : E → ℚ≥0) (factor rate : ℚ≥0)
    (oracle : (E → ℚ≥0) → Finset E × ℕ) {cap : ℕ} (paid : ∀ c, (oracle c).2 ≤ cap) (t : ℕ) :
    (loop w factor rate oracle t).2 ≤ t*cap := by
  induction t with
  | zero => simp [loop]
  | succ t ih =>
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih (paid (loop w factor rate oracle t).1.costs)

def runFactor {E : Type} [Fintype E] [DecidableEq E] (N : ℕ) (W : ℚ≥0) (factor : ℕ)
    (w : E → ℚ≥0) (oracle : (E → ℚ≥0) → Finset E × ℕ) : History E × ℕ :=
  loop (fun e => max ((N : ℚ≥0)⁻¹) (w e)) factor (factorRate N factor)
    (oracle ∘ penalizedCosts w factor) (factorRounds N W factor)

theorem runFactor_value {E : Type} [Fintype E] [DecidableEq E] (N : ℕ) (W : ℚ≥0) (factor : ℕ)
    (w : E → ℚ≥0) (oracle : (E → ℚ≥0) → Finset E × ℕ) :
    (runFactor N W factor w oracle).1 = runEdgeWithFactor N W factor w (fun c => (oracle c).1) :=
  loop_value ..

theorem runFactor_paid {E : Type} [Fintype E] [DecidableEq E] (N : ℕ) (W : ℚ≥0) (factor : ℕ)
    (w : E → ℚ≥0) (oracle : (E → ℚ≥0) → Finset E × ℕ)
    {cap : ℕ} (paid : ∀ c, (oracle c).2 ≤ cap) :
    (runFactor N W factor w oracle).2 ≤ factorRounds N W factor*cap := by
  exact loop_paid _ _ _ _ (fun c => paid (penalizedCosts w factor c)) _

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) : List (Finset (Edge n)) × ℕ :=
  let B := corridorAdjacency A w a
  let k := a * multiplier
  let rounds := runFactor (n*k) (originalTotal B w) (5*a)
    (originalWeight B (processed k w)) oracle
  (rounds.1.cuts.map (· ∪ RationalQuadraticCorridorFamily.paidArcs A w a),rounds.2)

theorem cuts_value {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) :
    (cuts A w a multiplier oracle).1 =
      RationalQuadraticCorridorFamily.cutsUsing A w a multiplier (fun c => (oracle c).1) := by
  simp only [cuts,runFactor_value]
  rfl

theorem cuts_paid {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n) × ℕ) {cap : ℕ}
    (paid : ∀ c, (oracle c).2 ≤ cap) :
    (cuts A w a multiplier oracle).2 ≤ (cuts A w a multiplier oracle).1.length*cap := by
  simp only [cuts,List.length_map,runFactor_value,RationalWeakFamily.runEdgeWithFactor_length]
  exact runFactor_paid _ _ _ _ oracle paid

end DirectedFlowCutGap.RationalCorridorOracleFees
