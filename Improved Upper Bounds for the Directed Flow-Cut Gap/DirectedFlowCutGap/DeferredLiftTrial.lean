import DirectedFlowCutGap.SelectedResidualDraw
import DirectedFlowCutGap.SelectedRowPlan

/-! Carry the paid mask beside the accepted residual cuts. Do not
construct the list of lifted cuts during the search. -/
namespace DirectedFlowCutGap.DeferredLiftTrial

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open MeasuredCheckedFactorWire (safe exhaustive)
open MeasuredBinaryCorridorTrial (history)
open MeasuredCheckedCorridor (step)
open MeasuredRoundTrial (Data prepare)
open SelectedResidualDraw (Cut lift)
open SelectedRowPlan (build build_eq build_cost overhead)
open MeasuredCommonArcs (maskSupport)
open RationalQuadraticCorridorFamily (paidArcs)

variable {n : ℕ}

abbrev Family (n : ℕ) := Adjacency n × List (Cut n)

def materialize (r : Family n) : List (Cut n) := r.2.map (fun X => lift r.1 X)

def finish (B : Adjacency n) (d : Data n) : Option (List (Cut n)) × ℕ :=
  let proposal := if n-1 ≤ d.b then
      let ds := MeasuredCorridorProposal.prepare B d.clipped
      (step B d.clipped ds.1 d.b (safe exhaustive n B d.clipped d.b),ds.2)
    else
      let shared := MeasuredZeroPricePlan.plan B d.clipped d.width
      (CheckedPrunedHistory.next B d.clipped d.b shared.1,shared.2)
  let out := history (originalWeight B d.clipped) d.N d.b d.rounds proposal.1
  (out.1.1.map (·.cuts),proposal.2+out.1.2+3+out.2)

theorem finish_eq (A B : Adjacency n) (w : Weights n) (a : ℕ) (d : Data n) :
    let eager := MeasuredRoundTrial.finish A B w a d
    let late := finish B d
    late.1.map (fun xs => xs.map (· ∪ paidArcs A w a)) = eager.1 ∧ late.2 = eager.2 := by
  simp only [finish,MeasuredRoundTrial.finish,Option.map_map,Function.comp_def,eq_self,and_self]

def trial (A : Adjacency n) (w : Weights n) (m input a : ℕ) : Option (Family n) × ℕ :=
  let plan := build A w a
  let data := prepare plan.1.1 w m input a
  let out := finish plan.1.1 data.1
  (out.1.map (fun cuts => (plan.1.2,cuts)),out.2+plan.2+2+data.2)

set_option maxHeartbeats 800000 in
attribute [local irreducible] build finish prepare AddressedReflexiveCorridor.buildRows MeasuredRoundTrial.finish in
theorem trial_spec (A : Adjacency n) (w : Weights n) (m input a : ℕ) (inside : a ≤ n) :
    let ref := MeasuredRoundTrial.trial A w m input a
    let late := trial A w m input a
    late.1.map materialize = ref.1 ∧ late.2 ≤ ref.2+overhead n := by
  obtain ⟨rows,mask⟩ := build_eq A w a
  let B := (AddressedReflexiveCorridor.buildRows A w a.bits).1
  let data := prepare B w m input a
  have cost := build_cost A w inside
  obtain ⟨agree,same⟩ := finish_eq A B w a data.1
  simp only [trial,MeasuredRoundTrial.trial,rows,Option.map_map,Function.comp_def,
    materialize,lift,mask]
  refine ⟨agree,?_⟩
  change (finish B data.1).2+(build A w a).2+2+data.2 ≤
    (MeasuredRoundTrial.finish A B w a data.1).2+
    (AddressedReflexiveCorridor.buildRows A w a.bits).2+2+data.2+overhead n
  omega

end DirectedFlowCutGap.DeferredLiftTrial
