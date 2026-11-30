import DirectedFlowCutGap.AddressedCompactAllocation
import DirectedFlowCutGap.BinaryNaturalOperations

/-! A compact append has three fixed writes. Their operand widths and the
recorded construction and interpreter fuel depend on the literal words. -/
namespace DirectedFlowCutGap.AddressedCompactScriptResources

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCompactAppend (plan)

def wordCap (width : ℕ) : ℕ := 100*(width+4)

def generationBudget (width : ℕ) : ℕ :=
  AddressedCachedHeapOperands.scalarBudget width width+128*(width+8)

def fuelBudget (width : ℕ) : ℕ :=
  200*(width+4)^2+6+3*(40*wordCap width+16*(width+3)+54)+1

private theorem encodedWidth (n : ℕ) : (DirectNaturalView.encode n).1.length ≤ n := by
  rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,Nat.size_eq_bits_len]
  exact BinaryNaturalOperations.size_le_self n

private theorem cellSize_le {c : Cell Bits} {width : ℕ} (bound : c.Bounded width) :
    cellSize c ≤ 2*width+3 := by
  cases c with
  | nil => simp only [cellSize]; omega
  | flag b => simp only [cellSize]; omega
  | pair a b =>
    obtain ⟨ha,hb⟩ := bound
    change a.length+b.length+3 ≤ _
    omega

private theorem update_width {length payload address : Bits} {cell : Cell Bits} {W : ℕ}
    (len : length.length ≤ W) (p : payload.length ≤ W) (a : address.length ≤ W) (c : cell.Bounded W) :
    let out := (AddressedCachedHeapOperands.update length payload address cell).1
    out.1.length ≤ wordCap W ∧ out.2.length ≤ wordCap W := by
  let next := addCanonical length [true]
  let copied := copyCell cell
  let payloadFee := DirectNaturalView.encode copied.2
  let zero := isZero next.1
  let prior := predecessor next.1
  let cost := CachedScalarRead.sumMeasured [zero.2,prior.2,6]
  let addressFee := DirectNaturalView.encode cost.1
  have nextWidth : next.1.length ≤ W+2 := (AddressedCachedHeapOperands.sum_width length [true]).trans (by
    simp only [List.length_cons,List.length_nil]
    omega)
  have copyFee : copied.2 ≤ 8*(W+1) := copyCell_bound c
  have z : zero.2 ≤ 4*(W+3) := (isZero_spec next.1).2.trans (by omega)
  have v : prior.2 ≤ 32*(W+3) := (predecessor_spec next.1).2.2.trans (by omega)
  have sum : cost.1 ≤ 36*(W+3)+6 := by
    unfold cost
    rw [CachedScalarRead.sum_value]
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  have pWidth : payloadFee.1.length ≤ 8*(W+1) := (encodedWidth _).trans copyFee
  have aWidth : addressFee.1.length ≤ 36*(W+3)+6 := (encodedWidth _).trans sum
  change (addCanonical payload payloadFee.1).1.length ≤ wordCap W ∧
    (addCanonical address addressFee.1).1.length ≤ wordCap W
  have paySize := AddressedCachedHeapOperands.sum_width payload payloadFee.1
  have addrSize := AddressedCachedHeapOperands.sum_width address addressFee.1
  unfold wordCap
  omega

set_option maxHeartbeats 900000 in
theorem plan_bounds {extent length payload address : Bits} {cell : Cell Bits} {W : ℕ}
    (ex : extent.length ≤ W) (len : length.length ≤ W) (p : payload.length ≤ W) (a : address.length ≤ W)
    (cellFit : cell.Bounded W) :
    let script := plan extent length payload address cell
    script.work ≤ generationBudget W ∧
    (∀ row ∈ script.commands, match row with
      | .write dst payload => dst.length ≤ wordCap W ∧ payload.length ≤ wordCap W
      | .copy _ _ => False) ∧
    (AddressedCachedAllocation.fuelPlan extent script).1 ≤ fuelBudget W := by
  let script := plan extent length payload address cell
  let one := addCanonical extent [true]
  let two := addCanonical one.1 [true]
  let data := AddressedCachedHeapAppend.encodeCellPaid cell
  let counters := AddressedCachedHeapOperands.update length payload address cell
  have fstWidth : one.1.length ≤ W+2 := (AddressedCachedHeapOperands.sum_width extent [true]).trans (by
    simp only [List.length_cons,List.length_nil]
    omega)
  have sndWidth : two.1.length ≤ W+4 := (AddressedCachedHeapOperands.sum_width one.1 [true]).trans (by
    simp only [List.length_cons,List.length_nil]
    omega)
  have dataWidth : data.1.length ≤ wordCap W := by
    have w := AddressedCachedHeapAppend.encode_length cell
    have q := cellSize_le cellFit
    rw [show data.1=AddressedCachedHeapAppend.encodeCell cell from (AddressedCachedHeapAppend.encode_paid cell).1]
    unfold wordCap
    omega
  have tailWidths := update_width len p a cellFit
  have ranges : ∀ row ∈ script.commands, match row with
      | .write dst payload => dst.length ≤ wordCap W ∧ payload.length ≤ wordCap W
      | .copy _ _ => False := by
    intro row listed
    have choices : row=.write extent data.1 ∨ row=.write one.1 counters.1.1 ∨ row=.write two.1 counters.1.2 := by
      simpa only [script,plan,List.mem_cons,List.not_mem_nil,or_false] using listed
    obtain ⟨paidWidth,addrWidth⟩ := tailWidths
    rcases choices with fixed|fixed|fixed
    · rw [fixed]; exact ⟨by unfold wordCap; omega,dataWidth⟩
    · rw [fixed]; exact ⟨by unfold wordCap; omega,paidWidth⟩
    · rw [fixed]; exact ⟨by unfold wordCap; omega,addrWidth⟩
  have oneFee : one.2 ≤ 32*(W+4) := (canonical_charges (B:=W+2) (by omega)
      (by simp only [List.length_cons,List.length_nil]; omega)).1
  have twoFee : two.2 ≤ 32*(W+4) := (canonical_charges (B:=W+2) fstWidth
      (by simp only [List.length_cons,List.length_nil]; omega)).1
  have computed := AddressedCachedHeapOperands.update_paid length payload address cell len p a cellFit
  have dataFee : data.2 ≤ 32*W+56 := by
    have budget := (AddressedCachedHeapAppend.encode_paid cell).2
    have size := cellSize_le cellFit
    change data.2 ≤ _ at budget
    omega
  have available := AddressedCachedAllocation.fuelPlan_bound extent script (wordCap W)
    (fun row member => by
      have bounded := ranges row member
      cases row with
      | copy => exact False.elim bounded
      | write => exact bounded)
  refine ⟨?_,ranges,?_⟩
  · change one.2+two.2+data.2+counters.2+16 ≤ generationBudget W
    change counters.2 ≤ _ at computed
    unfold generationBudget
    omega
  · dsimp only at available
    change (AddressedCachedAllocation.fuelPlan extent script).1 ≤
      200*(extent.length+3+1)^2+6+3*(40*wordCap W+16*(extent.length+3)+54)+1 at available
    apply available.trans
    unfold fuelBudget
    have square : 200*(extent.length+3+1)^2 ≤ 200*(W+4)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    omega

private def WriteBound (width : ℕ) : PayloadTrieCommands.Command → Prop
  | .write destination word => destination.length ≤ width ∧ word.length ≤ width
  | .copy _ _ => False

private theorem script_sizes (commands : List PayloadTrieCommands.Command) (width : ℕ) (limit : Bits)
    (valid : ∀ command ∈ commands, WriteBound width command) :
    PreparedPayloadTrieCommands.scriptSize commands ≤ commands.length*(2*width+1) ∧
    PayloadTrieCommandProgram.cellBudget commands limit ≤ commands.length*(5*width+limit.length+7) := by
  induction commands with
  | nil => simp [PreparedPayloadTrieCommands.scriptSize,PayloadTrieCommandProgram.cellBudget]
  | cons head tail ih =>
    have fields := valid head List.mem_cons_self
    obtain ⟨script,physical⟩ := ih (fun command present => valid command (List.mem_cons_of_mem _ present))
    cases head with
    | copy _ _ => exact False.elim fields
    | write address word =>
      obtain ⟨dst,payload⟩ := fields
      constructor
      · change word.length+address.length+1+PreparedPayloadTrieCommands.scriptSize tail ≤
          (tail.length+1)*(2*width+1)
        rw [Nat.add_mul,Nat.one_mul]
        omega
      · change 5*address.length+limit.length+6+1+PayloadTrieCommandProgram.cellBudget tail limit ≤
          (tail.length+1)*(5*width+limit.length+7)
        rw [Nat.add_mul,Nat.one_mul]
        omega

def layoutBudget (width : ℕ) : ℕ := 100*wordCap width+100

def appendBudget (records width : ℕ) : ℕ :=
  let sizes := 6*wordCap width+3
  let prepared := records+(7*sizes+6)
  let steps := fuelBudget width
  generationBudget width+64*prepared^3+18*sizes+25+
    ImmutableReferenceTerminal.completeBound 244 prepared prepared steps+32*(steps+1)+12

set_option maxHeartbeats 900000 in
theorem physical_bounds (prior : BitState 244) (typed : BinaryPayloadTrie.Store)
    {length payload address : Bits} {cell : Cell Bits} {W : ℕ}
    (extent : typed.next.length ≤ W) (len : length.length ≤ W) (p : payload.length ≤ W)
    (a : address.length ≤ W) (cellFit : cell.Bounded W) :
    let script := plan typed.next length payload address cell
    AddressedArrayContinuation.cells script+PayloadTrieReserveCommandProgram.cellBudget typed script.commands script.count ≤
      layoutBudget W ∧
    AddressedCompactAllocation.appendBudget prior typed.next length payload address cell ≤ appendBudget prior.records W := by
  let script := plan typed.next length payload address cell
  obtain ⟨work,ranges,fuel⟩ := plan_bounds extent len p a cellFit
  have three : script.commands.length=3 := rfl
  have count : script.count=[true,true] := rfl
  let limit := (BinaryPayloadTrie.allocate typed script.count).1.1.next
  have cap : limit.length ≤ W+3 := by
    have raw := AddressedCachedHeapOperands.sum_width typed.next [true,true]
    change limit.length ≤ _ at raw
    simp only [List.length_cons,List.length_nil] at raw
    omega
  have reserve : CanonicalArithmeticProgram.rawCells false typed.next script.count ≤ 2*W+7 := by
    have cost := BinaryAdditionProgram.cells_bound false typed.next script.count
    rw [count] at cost
    simp only [List.length_cons,List.length_nil] at cost
    change BinaryAdditionProgram.cells false typed.next [true,true] ≤ _
    omega
  obtain ⟨sizes,needed⟩ := script_sizes script.commands (wordCap W) limit ranges
  rw [three] at sizes needed
  have prep : AddressedArrayContinuation.cells script ≤ 7*(6*wordCap W+3)+6 := by
    unfold AddressedArrayContinuation.cells
    rw [count]
    simp only [List.length_cons,List.length_nil]
    omega
  have amount : PayloadTrieReserveCommandProgram.cellBudget typed script.commands script.count ≤
      15*wordCap W+6*W+40 := by
    change CanonicalArithmeticProgram.rawCells false typed.next script.count+limit.length+
      PayloadTrieCommandProgram.cellBudget script.commands limit ≤ _
    unfold wordCap at needed ⊢
    omega
  refine ⟨?_,?_⟩
  · change AddressedArrayContinuation.cells script+
      PayloadTrieReserveCommandProgram.cellBudget typed script.commands script.count ≤ layoutBudget W
    unfold layoutBudget wordCap at prep amount ⊢
    omega
  · have allSizes : PreparedPayloadTrieCommands.scriptSize (plan typed.next length payload address cell).commands ≤
        6*wordCap W+3 := by
      change PreparedPayloadTrieCommands.scriptSize script.commands ≤ _
      omega
    unfold AddressedCompactAllocation.appendBudget appendBudget
    dsimp only [AddressedArrayContinuation.records]
    unfold ImmutableReferenceTerminal.completeBound ImmutableReferenceSimulation.stepBound
      ImmutableReferenceSimulation.runBound
    gcongr

end DirectedFlowCutGap.AddressedCompactScriptResources
