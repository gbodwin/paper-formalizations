import DirectedFlowCutGap.AddressedCachedAppendBudget
import DirectedFlowCutGap.AddressedCachedCellRead

/-! Meter a successful addressed allocation using polynomial bounds on the
old physical records and the logical operands of the actual generated script. -/
namespace DirectedFlowCutGap.AddressedCachedWorkBound

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal
open AddressedCachedAppendBudget (parts span part_count width_bound width_poly script_size
  allocation_bounds fresh_poly instructions_poly fuel_poly)
open PreparedPayloadTrieArrayBatch (generate total width)
open AddressedCachedHeapReadback (readBudget)

private theorem readBudget_mono {h h' w w' k k' : ℕ} (heap : h ≤ h') (word : w ≤ w') (key : k ≤ k') :
    readBudget h w k ≤ readBudget h' w' k' := by
  dsimp only [readBudget,completeBound,runBound,stepBound]
  gcongr

private theorem complete_mono {C h h' w w' t t' : ℕ} (heap : h ≤ h') (word : w ≤ w') (steps : t ≤ t') :
    completeBound C h w t ≤ completeBound C h' w' t' := by
  unfold completeBound runBound stepBound
  gcongr

private theorem extent_mono {H K : ℕ} (less : H ≤ K) :
    AddressedRetainedExtent.budget H ≤ AddressedRetainedExtent.budget K := by
  unfold AddressedRetainedExtent.budget
  have budget := complete_mono (C:=5) less less (show 4*H+1 ≤ 4*K+1 by omega)
  omega

def appendBudget (P M B : ℕ) : ℕ :=
  let K := 3*M
  let W := 1024*M^2
  let D := 4*M
  let N := P+100000*M^3
  let T := 400000*M^3
  3*readBudget (P+6*K+3) P K+16*(P+1)^2+32*(K+1)^2+384*(K+2)+16*(2*B+3)+
    AddressedCachedHeapOperands.scalarBudget P B+185+(3*(1024*(W+2)^2)+1)+
    64*N^3+18*(D*(2*W+1))+completeBound 244 N N T

def allocationBudget (C P M B : ℕ) : ℕ :=
  let T := 400000*M^3
  appendBudget P M B+AddressedRetainedExtent.budget (P+1)+4*P+
    12*B+controlCost C+24*(T+1)+8*(T+1)+53

@[gcongr] theorem allocationBudget_mono {C P P' M M' B B' : ℕ}
    (phys : P ≤ P') (operands : M ≤ M') (logical : B ≤ B') :
    allocationBudget C P M B ≤ allocationBudget C P' M' B' := by
  dsimp only [allocationBudget,appendBudget,readBudget,AddressedRetainedExtent.budget,
    AddressedCachedHeapOperands.scalarBudget,completeBound,runBound,stepBound]
  gcongr

def readInstructionBudget (C P E B : ℕ) : ℕ :=
  let K := E+B+4
  2*readBudget (P+2*K+1) P K+16*(B+P+1)+64*(K+2)+12*P+54+4*B+13+controlCost C

@[gcongr] theorem readInstructionBudget_mono {C P P' E E' B B' : ℕ}
    (phys : P ≤ P') (extents : E ≤ E') (logical : B ≤ B') :
    readInstructionBudget C P E B ≤ readInstructionBudget C P' E' B' := by
  dsimp only [readInstructionBudget,readBudget,completeBound,runBound,stepBound]
  gcongr

theorem read_paid {C P E B h : ℕ} {base address : Bits}
    (phys : h ≤ P) (range : base.length ≤ E) (logical : address.length ≤ B) :
    AddressedCachedCellRead.budget h base address+4*B+13+controlCost C ≤ readInstructionBudget C P E B := by
  let key := AddressedCachedCellRead.keyWidth base address
  have bound : key ≤ E+B+4 := by unfold key AddressedCachedCellRead.keyWidth; omega
  have charge := readBudget_mono (show h+2*key+1 ≤ P+2*(E+B+4)+1 by omega) phys bound
  unfold AddressedCachedCellRead.budget readInstructionBudget
  change 2*readBudget (h+2*key+1) h key+16*(address.length+h+1)+64*(key+2)+12*h+54+4*B+13+controlCost C ≤
    2*readBudget (P+2*(E+B+4)+1) P (E+B+4)+16*(B+P+1)+64*(E+B+4+2)+12*P+54+4*B+13+controlCost C
  omega

set_option maxHeartbeats 1000000 in
theorem allocation_paid (prior : BitState 244) (base : Bits) (typed : BinaryPayloadTrie.Store)
    (cache : CachedReferenceHeap.Store) (cell : Cell Bits) {C H B t : ℕ}
    (count : cache.cells.size ≤ H) (cells : ImmutableReferenceSimulation.Heap.Bounded B cache.cells.toList)
    (item : cell.Bounded B) :
    let plan := generate typed.next (parts cache cell base)
    t ≤ PayloadTrieReserveCommandProgram.stepBudget typed plan.commands plan.count →
      AddressedCachedHeapAppendReadback.chargedBudget prior.heap.length B prior base cache.cells.size cell plan t+
        AddressedRetainedExtent.budget (prior.heap.length+1)+4*prior.heap.length+
        12*B+controlCost C+24*((AddressedCachedAllocation.fuelPlan typed.next plan).1+1)+8*(t+1)+53 ≤
      allocationBudget C prior.records (base.length+typed.next.length+H+B+10) B := by
  let P := prior.records
  let M := base.length+typed.next.length+H+B+10
  let K := 3*M
  let W := 1024*M^2
  let D := 4*M
  let N := P+100000*M^3
  let T := 400000*M^3
  let input := parts cache cell base
  let plan := generate typed.next input
  let k := AddressedCachedHeapOperands.keyWidth base cache.cells.size
  let n := AddressedCachedHeapAppendReadback.records prior base cache.cells.size plan
  change t ≤ PayloadTrieReserveCommandProgram.stepBudget typed plan.commands plan.count → _
  intro ran
  have hP : prior.heap.length ≤ P := by unfold P State.records; omega
  have fitWidth : width typed.next input ≤ W := (width_bound cache cell base typed.next count cells item).trans
    (width_poly base.length typed.next.length H B)
  have fitTotal : total input ≤ D := by
    rw [show total input = 3*cache.cells.size+11 from span cache cell base]
    unfold D M
    omega
  have fitK : k ≤ K := by
    have digits : cache.cells.size.size ≤ H := (Nat.size_le.mpr Nat.lt_two_pow_self).trans count
    unfold k K M AddressedCachedHeapOperands.keyWidth
    omega
  have ⟨fresh,steps⟩ := allocation_bounds typed cache cell base count cells item
  have fitN : n ≤ N := by
    have bound := fresh.trans (fresh_poly base.length typed.next.length H B)
    change 6*k+3+AddressedArrayContinuation.cells plan+
      PayloadTrieReserveCommandProgram.cellBudget typed plan.commands plan.count ≤ 100000*M^3 at bound
    change P+6*k+3+AddressedArrayContinuation.cells plan ≤ P+100000*M^3
    omega
  have fitT : t ≤ T := ran.trans (steps.trans (instructions_poly base.length typed.next.length H B))
  have fuel : (AddressedCachedAllocation.fuelPlan typed.next plan).1 ≤ T :=
    fuel_poly typed cache cell base count cells item
  have size : PreparedPayloadTrieCommands.scriptSize plan.commands ≤ D*(2*W+1) := by
    apply (script_size typed.next input).trans
    gcongr
  have script : plan.work ≤ 3*(1024*(W+2)^2)+1 := by
    have meter := (PreparedPayloadTrieArrayBatch.generate_bounds typed.next input).2.2.1
    change plan.work ≤ input.length*(1024*(width typed.next input+2)^2)+1 at meter
    rw [show input.length = 3 from part_count cache cell base] at meter
    exact meter.trans (by gcongr)
  have small : cellSize cell ≤ 2*B+3 := by
    cases cell with
    | nil => change 1 ≤ 2*B+3; omega
    | flag => change 2 ≤ 2*B+3; omega
    | pair left right =>
      obtain ⟨a,b⟩ := item
      change left.length+right.length+3 ≤ 2*B+3
      omega
  have prices : readBudget (prior.heap.length+6*k+3) prior.heap.length k ≤ readBudget (P+6*K+3) P K :=
    readBudget_mono (by omega) hP fitK
  have entire : completeBound 244 n n t ≤ completeBound 244 N N T := complete_mono fitN fitN fitT
  have heapSquare : (prior.heap.length+1)^2 ≤ (P+1)^2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hP 1) 2
  have keySquare : (k+1)^2 ≤ (K+1)^2 := Nat.pow_le_pow_left (Nat.add_le_add_right fitK 1) 2
  have heapCube : n^3 ≤ N^3 := Nat.pow_le_pow_left fitN 3
  have scalar : AddressedCachedHeapOperands.scalarBudget prior.heap.length B ≤
      AddressedCachedHeapOperands.scalarBudget P B := by
    unfold AddressedCachedHeapOperands.scalarBudget
    gcongr
  have core : AddressedCachedHeapAppendReadback.chargedBudget prior.heap.length B prior base cache.cells.size cell plan t ≤
      appendBudget P M B := by
    unfold AddressedCachedHeapAppendReadback.chargedBudget appendBudget
    change 3*readBudget (prior.heap.length+6*k+3) prior.heap.length k+16*(prior.heap.length+1)^2+
      32*(k+1)^2+384*(k+2)+16*cellSize cell+AddressedCachedHeapOperands.scalarBudget prior.heap.length B+185+
      plan.work+64*n^3+18*PreparedPayloadTrieCommands.scriptSize plan.commands+completeBound 244 n n t ≤
      3*readBudget (P+6*K+3) P K+16*(P+1)^2+32*(K+1)^2+384*(K+2)+16*(2*B+3)+
      AddressedCachedHeapOperands.scalarBudget P B+185+(3*(1024*(W+2)^2)+1)+
      64*N^3+18*(D*(2*W+1))+completeBound 244 N N T
    omega
  have recovered := extent_mono (Nat.add_le_add_right hP 1)
  unfold allocationBudget
  change AddressedCachedHeapAppendReadback.chargedBudget prior.heap.length B prior base cache.cells.size cell plan t+
    AddressedRetainedExtent.budget (prior.heap.length+1)+4*prior.heap.length+
    12*B+controlCost C+24*((AddressedCachedAllocation.fuelPlan typed.next plan).1+1)+8*(t+1)+53 ≤
    appendBudget P M B+AddressedRetainedExtent.budget (P+1)+4*P+
    12*B+controlCost C+24*(T+1)+8*(T+1)+53
  omega

end DirectedFlowCutGap.AddressedCachedWorkBound
