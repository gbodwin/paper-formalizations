import DirectedFlowCutGap.RationalQuadraticCorridorFamily
import DirectedFlowCutGap.MeasuredRescaleWire
import DirectedFlowCutGap.RationalUniversalEdgeFactor
import DirectedFlowCutGap.MeasuredFamilySampler

/-! The graph-only input wire supplies the exact original factor with the
existing general evaluator, including its exhaustive branch. -/
namespace DirectedFlowCutGap.RationalQuadraticCorridorWire

open scoped NNReal NNRat ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal)
open ExactFlowCutGap (efg)
open RationalTunableEdgeFamily (originalTotal_value)

private abbrev Edge (n : ℕ) := Fin n × Fin n

abbrev Outcome := Σ n : ℕ, ℕ × List (Finset (Edge n))

private def runUsing (clipped : Bool) (source : Bits) (multiplier : ℕ) : Option Outcome := do
  let ⟨n,(A,w)⟩ ← MeasuredRescaleWire.unpack source
  let W := originalTotal A w
  if 2 ≤ n ∧ 0 < multiplier ∧ 1 ≤ W then
    let a := RationalUniversalEdgeFactor.compute n W
    let candidate := if clipped then RationalQuadraticCorridorFamily.runClipped A w a multiplier
      else RationalQuadraticCorridorFamily.run A w a multiplier
    let L ← candidate
    pure ⟨n,(a,L)⟩
  else none

def run (source : Bits) (multiplier : ℕ) : Option Outcome :=
  runUsing false source multiplier

def runClipped (source : Bits) (multiplier : ℕ) : Option Outcome :=
  runUsing true source multiplier

private theorem runUsing_sound {clipped : Bool} {source : Bits} {multiplier n a : ℕ} {L : List (Finset (Edge n))}
    (returned : runUsing clipped source multiplier = some ⟨n,(a,L)⟩) :
    ∃ (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ ∧
      2 ≤ n ∧ 0 < multiplier ∧ 1 ≤ originalTotal A w ∧
      a = efg n (totalEdgeWeight (graph A) (weights w)) ∧
      0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  unfold runUsing at returned
  obtain ⟨⟨m,⟨A,w⟩⟩, parsed, branch⟩ := Option.bind_eq_some_iff.mp returned
  dsimp only at branch
  split at branch
  · rename_i input
    obtain ⟨xs, output, identity⟩ := Option.bind_eq_some_iff.mp branch
    have parts := Option.some.inj identity
    cases parts
    have exactFactor : RationalUniversalEdgeFactor.compute n (originalTotal A w) =
        efg n (totalEdgeWeight (graph A) (weights w)) := by
      rw [RationalUniversalEdgeFactor.compute_eq,originalTotal_value]
    cases clipped
    · simp only [Bool.false_eq_true, ite_false] at output
      obtain ⟨guarded,rfl⟩ := RationalQuadraticCorridorFamily.run_returns A w
        (RationalUniversalEdgeFactor.compute n (originalTotal A w)) multiplier output
      exact ⟨A,w,parsed,input.1,input.2.1,input.2.2,exactFactor,
        RationalQuadraticCorridorFamily.cuts_spec input.1 input.2.1 A w input.2.2 exactFactor guarded⟩
    · simp only [ite_true] at output
      obtain ⟨guarded,rfl⟩ := RationalQuadraticCorridorFamily.runClipped_returns A w
        (RationalUniversalEdgeFactor.compute n (originalTotal A w)) multiplier output
      exact ⟨A,w,parsed,input.1,input.2.1,input.2.2,exactFactor,
        RationalQuadraticCorridorFamily.clipped_cuts_spec input.1 input.2.1 A w input.2.2 exactFactor guarded⟩
  · cases branch

theorem run_sound {source : Bits} {multiplier n a : ℕ} {L : List (Finset (Edge n))}
    (returned : run source multiplier = some ⟨n,(a,L)⟩) :
    ∃ (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ ∧
      2 ≤ n ∧ 0 < multiplier ∧ 1 ≤ originalTotal A w ∧
      a = efg n (totalEdgeWeight (graph A) (weights w)) ∧
      0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) :=
  runUsing_sound returned

theorem runClipped_sound {source : Bits} {multiplier n a : ℕ} {L : List (Finset (Edge n))}
    (returned : runClipped source multiplier = some ⟨n,(a,L)⟩) :
    ∃ (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ ∧
      2 ≤ n ∧ 0 < multiplier ∧ 1 ≤ originalTotal A w ∧
      a = efg n (totalEdgeWeight (graph A) (weights w)) ∧
      0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) :=
  runUsing_sound returned

theorem run_of_accept {source : Bits} {n multiplier : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (unit : 1 ≤ originalTotal A w)
    (accepted : RationalQuadraticCorridorGuard.guard A w
      (RationalUniversalEdgeFactor.compute n (originalTotal A w)) multiplier = true) :
    let a := RationalUniversalEdgeFactor.compute n (originalTotal A w)
    run source multiplier = some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩ := by
  have exactFactor : RationalUniversalEdgeFactor.compute n (originalTotal A w) =
      efg n (totalEdgeWeight (graph A) (weights w)) := by
    rw [RationalUniversalEdgeFactor.compute_eq,originalTotal_value]
  simp [run,runUsing,parsed,vertices,positive,unit,
    RationalQuadraticCorridorFamily.run_accepts vertices positive A w unit exactFactor accepted]

theorem runClipped_of_accept {source : Bits} {n multiplier : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (unit : 1 ≤ originalTotal A w)
    (accepted : RationalQuadraticCorridorGuard.clippedGuard A w
      (RationalUniversalEdgeFactor.compute n (originalTotal A w)) multiplier = true) :
    let a := RationalUniversalEdgeFactor.compute n (originalTotal A w)
    runClipped source multiplier = some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩ := by
  have exactFactor : RationalUniversalEdgeFactor.compute n (originalTotal A w) =
      efg n (totalEdgeWeight (graph A) (weights w)) := by
    rw [RationalUniversalEdgeFactor.compute_eq,originalTotal_value]
  simp [runClipped,runUsing,parsed,vertices,positive,unit,
    RationalQuadraticCorridorFamily.runClipped_accepts vertices positive A w unit exactFactor accepted]

abbrev Selected (n : ℕ) :=
  (Option (Finset (Edge n)) × ℕ) × EncodedSolverBits.Tape

abbrev DrawOutcome := Σ n : ℕ, ℕ × Selected n

def draw (source : Bits) (multiplier trials : ℕ) (tape : Bits) : Option DrawOutcome :=
  (run source multiplier).bind fun ⟨n,(a,L)⟩ =>
    ((MeasuredFamilySampler.draw L trials tape).1).map fun sample => ⟨n,(a,sample)⟩

theorem draw_of_family {source tape : Bits} {multiplier trials n a : ℕ}
    {L : List (Finset (Edge n))} (prepared : run source multiplier = some ⟨n,(a,L)⟩) :
    draw source multiplier trials tape =
      ((MeasuredFamilySampler.draw L trials tape).1).map
        (fun selected => (⟨n,(a,selected)⟩ : DrawOutcome)) := by
  unfold draw
  rw [prepared]
  rfl

theorem draw_enough {source tape : Bits} {multiplier trials n a : ℕ}
    {L : List (Finset (Edge n))} (prepared : run source multiplier = some ⟨n,(a,L)⟩)
    (enough : trials * FairBitWords.width L.length ≤ tape.length) :
    ∃ cut fee used, draw source multiplier trials tape =
      some ⟨n,(a,((cut,fee),(tape.drop used,used)))⟩ ∧
      used ≤ trials * FairBitWords.width L.length := by
  obtain ⟨cut,fee,used,played,usedBound⟩ := BinaryFamilySampler.choose_used L trials tape enough
  exact ⟨cut,fee,used,by simp only [draw_of_family prepared,MeasuredFamilySampler.draw_eq,played,
    Option.map_some],usedBound⟩

theorem draw_valid {source tape rest : Bits} {multiplier trials n a fee used : ℕ}
    {L : List (Finset (Edge n))} {cut : Finset (Edge n)}
    (prepared : run source multiplier = some ⟨n,(a,L)⟩)
    (returned : draw source multiplier trials tape = some ⟨n,(a,((some cut,fee),(rest,used)))⟩) :
    ∃ (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ ∧ Good A w cut := by
  rw [draw_of_family prepared,MeasuredFamilySampler.draw_eq] at returned
  obtain ⟨sample,played,wrapped⟩ := Option.map_eq_some_iff.mp returned
  have actual : sample = ((some cut,fee),(rest,used)) := by
    simpa using wrapped
  rw [actual] at played
  have supported := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials) played
  have member := (BinaryFamilySampler.choose_supported L trials supported).1 cut (by simp)
  obtain ⟨A,w,parsed,_,_,_,_,_,_,valid,_⟩ := run_sound prepared
  exact ⟨A,w,parsed,valid cut member⟩

theorem prepared_draw_law {source : Bits} {multiplier n a : ℕ}
    {L : List (Finset (Edge n))} (prepared : run source multiplier = some ⟨n,(a,L)⟩)
    (trials : ℕ) :
    ∃ (A : Adjacency n) (w : Weights n),
      MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ ∧
      let Q := trials * FairBitWords.width L.length
      let p := (EncodedSolverBits.fairTape Q).map
        (fun tape => (((MeasuredFamilySampler.draw L trials tape).1.map (fun r => r.1.1)).join))
      p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  obtain ⟨A,w,parsed,_,_,_,_,positive,_,_,marginal⟩ := run_sound prepared
  refine ⟨A,w,parsed,?_⟩
  intro Q p
  have law : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    have transferred := congrArg
      (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
        (BinaryFamilySampler.choose_binary L trials))
    simpa only [p,Q,MeasuredFamilySampler.draw_eq,PMF.map_comp,Function.comp_def,
      Option.map_map,Option.map_some,Option.join_some] using transferred
  rw [law]
  refine ⟨BinaryFamilySampler.choose_failure L positive trials,?_⟩
  intro e
  rw [BinaryFamilySampler.choose_marginal L positive trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ) / L.length := by
    positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (marginal e)

end DirectedFlowCutGap.RationalQuadraticCorridorWire
