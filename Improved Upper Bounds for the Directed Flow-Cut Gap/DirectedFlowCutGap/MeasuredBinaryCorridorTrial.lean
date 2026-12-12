import DirectedFlowCutGap.MeasuredCheckedPriceLoop

/-! A checked trial with retained price words. The successful and refused
outputs and the old fees are preserved. The additional ledger measures
price setup, queries and updates on the same run. -/
namespace DirectedFlowCutGap.MeasuredBinaryCorridorTrial

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight originalTotal Good)
open RationalQuadraticCorridorGuard (corridorAdjacency)
open RationalTunableEdgeFamily (processed)
open RationalWeakFamily (History factorRate penalizedCosts)
open MeasuredCheckedPriceRows (pack pack_value pack_fit pack_paid gains gains_paid gainBudget)
open MeasuredCheckedPriceLoop (Step loop view loop_value loop_paid priceBudget)
open MeasuredCheckedCorridor (Proposal rounds step)
open NNRatStoredBounds (Bounded)

def history {n : ℕ} (w : Edge n → ℚ≥0) (N b T : ℕ) (next : Step n) :
    (Option (History (Edge n)) × ℕ) × ℕ :=
  let fields := pack w
  let factors := gains fields.1 N b
  let out := loop fields.1 factors.1 b next T
  (view out,fields.2+factors.2+out.priceWork+3)

theorem history_value {n : ℕ} (w : Edge n → ℚ≥0) (N b T : ℕ) (next : Step n) :
    (history w N b T next).1 =
      RationalCheckedCorridorOracle.loopWithValidation
        (fun e => max ((N : ℚ≥0)⁻¹) (w e)) b (factorRate N b) (next ∘ penalizedCosts w b) T := by
  simp only [history,loop_value,pack_value]

def allowance {R : Type*} [Semiring R] (n B T : R) : R :=
  n*n*4+8*(n*n)+4+gainBudget n B+priceBudget n B T+3

theorem history_paid {n B : ℕ} (w : Edge n → ℚ≥0) (N b T : ℕ) (next : Step n)
    (fit : ∀ e, Bounded (w e) B)
    (nf : N.size ≤ B) (bf : b.size ≤ B) (df : (2*N).size ≤ B) :
    (history w N b T next).2 ≤ allowance n B T := by
  have fields := pack_fit w fit
  obtain ⟨gain,setup⟩ := gains_paid fields nf bf df
  have charged := (loop_paid fields gain bf next T (le_refl T)).1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (pack_paid w) setup) charged) 3

def trial {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) (suggest : Proposal n) :
    (Option (List (Finset (Edge n))) × ℕ) × ℕ :=
  let B := corridorAdjacency A w a
  let q := processed (a*m) w
  let pairs := MeasuredCorridorProposal.prepare B q
  let out := history (originalWeight B q) (n*(a*m)) (5*a) (rounds A w a m)
    (step B q pairs.1 (5*a) suggest)
  let answer := out.1.1.map fun h =>
    h.cuts.map (· ∪ RationalQuadraticCorridorFamily.paidArcs A w a)
  ((answer,pairs.2+out.1.2+3),out.2)

theorem trial_value {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) (suggest : Proposal n) :
    (trial A w a m suggest).1 = MeasuredCheckedCorridor.run A w a m suggest := by
  simp only [trial,history_value,MeasuredCheckedCorridor.run,
    RationalCheckedCorridorOracle.cutsWithValidation,rounds]

def baseWidth (n a m input : ℕ) : ℕ :=
  RationalClippedInputWidths.width (a*m) input + (n*(a*m)).size + (5*a).size + (2*(n*(a*m))).size

theorem trial_price_paid {n input : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ)
    (suggest : Proposal n) (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input) :
    (trial A w a m suggest).2 ≤ allowance n (baseWidth n a m input) (rounds A w a m) := by
  unfold trial
  apply history_paid
  · intro e
    exact NNRatStoredBounds.mono (RationalClippedInputWidths.bounded _ w (a*m) e (fit e.1 e.2))
      (by unfold baseWidth; omega)
  · unfold baseWidth; omega
  · unfold baseWidth; omega
  · unfold baseWidth; omega

def run {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) (suggest : Proposal n) :
    Option (List (Finset (Edge n))) × ℕ :=
  let out := trial A w a m suggest
  (out.1.1,out.1.2+out.2)

theorem run_value {n : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ) (suggest : Proposal n) :
    (run A w a m suggest).1 = (MeasuredCheckedCorridor.run A w a m suggest).1 := by
  simp only [run,trial_value]

theorem run_sound {n a m : ℕ} (vertices : 0 < n) (positive : 0 < m)
    (A : Adjacency n) (w : Weights n) (aPos : 0 < a) (bounded : a ≤ n)
    (suggest : Proposal n) {L : List (Finset (Edge n))}
    (ok : (run A w a m suggest).1 = some L) :
    0 < L.length ∧
      L.length ≤ 2*(n*m)*(⌈RationalWeakFamily.edgeMagnitude (n*(n*m)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  rw [run_value] at ok
  exact MeasuredCheckedCorridor.run_sound vertices positive A w aPos bounded suggest ok

def budget {n : ℕ} (A : Adjacency n) (w : Weights n) (a m input cap : ℕ) : ℕ :=
  MeasuredCheckedCorridor.budget A w a m input cap +
    allowance n (baseWidth n a m input) (rounds A w a m)

theorem run_paid {n input cap : ℕ} (A : Adjacency n) (w : Weights n) (a m : ℕ)
    (suggest : Proposal n) (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] input)
    (paid : ∀ c, (∀ e, Bounded (c e) (MeasuredCheckedCorridor.query A w a m input)) →
      (suggest c).2 ≤ cap) :
    (run A w a m suggest).2 ≤ budget A w a m input cap := by
  have prior := MeasuredCheckedCorridor.run_paid A w a m suggest fit paid
  rw [← trial_value] at prior
  exact Nat.add_le_add prior (trial_price_paid A w a m suggest fit)

end DirectedFlowCutGap.MeasuredBinaryCorridorTrial
