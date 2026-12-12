import DirectedFlowCutGap.SelectedResidualMask

/-! Encode only the chosen union. Compare directly with the former
draw from the family obtained by lifting every residual cut. -/
namespace DirectedFlowCutGap.SelectedResidualDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)
open MeasuredCommonArcs (maskSupport)
open DefaultDrawProjection (Result project draw_map)
open SelectedResidualMask (build build_eq build_paid budget)
open MeasuredDirectDemandMask (table table_cell)
open MeasuredDefaultFamilySampler (draw)

abbrev Cut (n : ℕ) := Finset (Edge n)

variable {n : ℕ}

def lift (paid : Adjacency n) (cut : Cut n) := cut ∪ maskSupport paid

def emit (paid : Adjacency n) (answer : Result (Cut n)) : Bits × ℕ :=
  let mask := build paid answer.1.1
  let encoded := MeasuredPairedOutputCodec.edge ⟨n,.cut mask.1,answer.2.1⟩
  (encoded.1,mask.2+encoded.2+2)

private def legacyMask (C : Cut n) : Adjacency n × ℕ :=
  table fun s t : Fin n => (decide ((s,t) ∈ C),2)

private def legacy (answer : Result (Cut n)) : Bits × ℕ :=
  let mask := legacyMask answer.1.1
  let encoded := MeasuredPairedOutputCodec.edge ⟨n,.cut mask.1,answer.2.1⟩
  (encoded.1,mask.2+encoded.2+2)

private theorem emit_refines (paid : Adjacency n) (answer : Result (Cut n)) :
    let old := legacy (project (lift paid) answer)
    (emit paid answer).1 = old.1 ∧ (emit paid answer).2 ≤ old.2 + budget n := by
  have mask (C : Cut n) :
      (legacyMask C).1 = DirectDemandWire.mask C := by
    apply Vector.ext
    intro s hs
    apply Vector.ext
    intro t ht
    rw [legacyMask,table_cell _ ⟨s,hs⟩ ⟨t,ht⟩]
    simp only [DirectDemandWire.mask,Vector.getElem_ofFn]
  simp only [emit,build_eq,legacy,project]
  rw [mask (lift paid answer.1.1)]
  unfold lift
  have cost := build_paid paid answer.1.1
  exact ⟨rfl,by omega⟩

def drawCuts (paid : Adjacency n) (cuts : List (Cut n)) (tape : Bits) : Option Bits × ℕ :=
  if positive : 0 < cuts.length then
    let selected := draw cuts positive tape
    match selected.1 with
    | none => (none,selected.2+1)
    | some answer =>
      let encoded := emit paid answer
      (some encoded.1,selected.2+encoded.2+1)
  else (none,1)

private def eager (cuts : List (Cut n)) (tape : Bits) : Option Bits × ℕ :=
  if positive : 0 < cuts.length then
    let selected := draw cuts positive tape
    match selected.1 with
    | none => (none,selected.2+1)
    | some answer =>
      let encoded := legacy answer
      (some encoded.1,selected.2+encoded.2+1)
  else (none,1)

theorem draw_spec (paid : Adjacency n) (cuts : List (Cut n)) (tape : Bits) :
    let old := AddressedRationalCycleWire.drawCuts (cuts.map (lift paid)) tape
    let new := drawCuts paid cuts tape
    new.1 = old.1 ∧ new.2 ≤ old.2 + budget n := by
  have same (xs : List (Cut n)) : AddressedRationalCycleWire.drawCuts xs tape = eager xs tape := rfl
  rw [same]
  by_cases pos : 0 < cuts.length
  · have mapped : 0 < (cuts.map (lift paid)).length := by simpa only [List.length_map] using pos
    simp only [drawCuts,eager,dite_eq_left pos,dite_eq_left mapped,draw_map _ cuts pos]
    cases hit : (draw cuts pos tape).1 with
    | none => simp
    | some answer =>
      obtain ⟨equal,paidFee⟩ := emit_refines paid answer
      simp only [Option.map_some,equal]
      exact ⟨trivial,by omega⟩
  · simp [drawCuts,eager,pos]

end DirectedFlowCutGap.SelectedResidualDraw
