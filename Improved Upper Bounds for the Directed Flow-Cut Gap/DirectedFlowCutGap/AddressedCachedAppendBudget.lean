import DirectedFlowCutGap.AddressedCachedAllocation

/-! Size bounds for the actual script operands. The bounds depend on the
logical cache count and literal widths, independently of retained old copies
in the physical heap. -/
namespace DirectedFlowCutGap.AddressedCachedAppendBudget

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedHeapAppend (encodeCellPaid encode_length encode_paid sourcesAt)
open AddressedCachedHeapOperands (sum_width)
open PreparedPayloadTrieArrayBatch (Part total width generate)

def parts (cache : CachedReferenceHeap.Store) (cell : Cell Bits) (base : Bits) : List Part :=
  (AddressedCachedHeapAppend.parts cache cell (sourcesAt cache base)).1

theorem part_count (cache : CachedReferenceHeap.Store) (cell : Cell Bits) (base : Bits) :
    (parts cache cell base).length = 3 := rfl

theorem span (cache : CachedReferenceHeap.Store) (cell : Cell Bits) (base : Bits) :
    total (parts cache cell base) = 3*cache.cells.size+11 := by
  change cache.cells.size+3+(cache.cellPrefix.size+3+(cache.countPrefix.size+3+0)) = _
  rw [cache.cell_size,cache.count_size]
  omega

private theorem size_le_value (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem add_extent_width {before count after : Bits} (exact : after = (addCanonical before count).1) :
    after.length = (value after).size := by
  rw [exact,(canonical_values before count).1,(canonical_values before count).2.2.1]

def widthBound (base extent H B : ℕ) : ℕ :=
  extent+3*(base+2*H+8)+(4*B+6)+2*CachedHeapWidths.readerWidth (H+1) B+3*(3*H+11)+8

set_option maxHeartbeats 850000 in
theorem width_bound (cache : CachedReferenceHeap.Store) (cell : Cell Bits) (base extent : Bits) {H B : ℕ}
    (count : cache.cells.size ≤ H) (cells : ImmutableReferenceSimulation.Heap.Bounded B cache.cells.toList)
    (item : cell.Bounded B) :
    width extent (parts cache cell base) ≤ widthBound base.length extent.length H B := by
  let sources := sourcesAt cache base
  let updated := CachedBinaryAppend.counters cache cell
  let scalar := CachedHeapWidths.readerWidth (H+1) B
  have key (amount : ℕ) : (addCanonical base (DirectNaturalView.encode amount).1).1.length ≤ base.length+amount+1 := by
    have planned := sum_width base (DirectNaturalView.encode amount).1
    change (addCanonical base (DirectNaturalView.encode amount).1).1.length ≤ base.length+amount.bits.length+1 at planned
    rw [Nat.size_eq_bits_len] at planned
    have count := size_le_value amount
    omega
  have first : sources.cells.length ≤ base.length+2*H+8 := by
    have bound := key 2
    change sources.cells.length ≤ base.length+2+1 at bound
    omega
  have second : sources.payloadCounters.length ≤ base.length+2*H+8 := by
    have bound := key (cache.cells.size+4)
    change sources.payloadCounters.length ≤ base.length+(cache.cells.size+4)+1 at bound
    omega
  have third : sources.addressCounters.length ≤ base.length+2*H+8 := by
    have bound := key (cache.cells.size+cache.cellPrefix.size+6)
    change sources.addressCounters.length ≤ base.length+(cache.cells.size+cache.cellPrefix.size+6)+1 at bound
    rw [cache.cell_size] at bound
    omega
  obtain ⟨_,_,payload,address,_⟩ := CachedControllerStorage.append_operands count cells item
  have equal := CachedBinaryAppend.counter_values cache cell
  have a : (DirectNaturalView.encode updated.payload).1.length ≤ scalar :=
    (Nat.size_eq_bits_len _).le.trans (by rwa [equal.1])
  have b : (DirectNaturalView.encode updated.addresses).1.length ≤ scalar :=
    (Nat.size_eq_bits_len _).le.trans (by rwa [equal.2.1])
  have data : (encodeCellPaid cell).1.length ≤ 4*B+6 := by
    rw [(encode_paid cell).1]
    apply (encode_length cell).trans
    cases cell with
    | nil | flag => simp [cellSize]
    | pair l r =>
      obtain ⟨left,right⟩ := item
      change 2*(l.length+r.length+3) ≤ 4*B+6
      omega
  have count' := span cache cell base
  change extent.length+(sources.cells.length+(encodeCellPaid cell).1.length+
    (sources.payloadCounters.length+(DirectNaturalView.encode updated.payload).1.length+
    (sources.addressCounters.length+(DirectNaturalView.encode updated.addresses).1.length+0)))+
    3*total (parts cache cell base)+8 ≤ _
  rw [count']
  unfold widthBound
  change _ ≤ extent.length+3*(base.length+2*H+8)+(4*B+6)+2*scalar+3*(3*H+11)+8
  omega

theorem counter_width (H B : ℕ) : CachedHeapWidths.readerWidth (H+1) B ≤ 64*(H+B+4)^2 := by
  let M := H+B+4
  have count : H+2 ≤ M := by unfold M; omega
  have digits : max B (H+2).size+1 ≤ M := by
    have bits := size_le_value (H+2)
    have limits : max B (H+2).size ≤ H+B+2 := max_le (by omega) (by omega)
    unfold M
    omega
  have pos : B ≤ 64*M^2 := by
    have lower : B ≤ M := by unfold M; omega
    have one : 1 ≤ M := by unfold M; omega
    nlinarith
  apply max_le pos
  refine (size_le_value _).trans ?_
  change 64*(H+2)*(max B (H+2).size+1) ≤ 64*M^2
  simp only [Nat.pow_two,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 64 (Nat.mul_le_mul count digits)

theorem width_poly (base extent H B : ℕ) :
    widthBound base extent H B ≤ 1024*(base+extent+H+B+10)^2 := by
  let M := base+extent+H+B+10
  have positive : 1 ≤ M := by unfold M; omega
  have grows : H+B+4 ≤ M := by unfold M; omega
  have counters := (counter_width H B).trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left grows 2))
  have linear : extent+3*(base+2*H+8)+(4*B+6)+3*(3*H+11)+8 ≤ 100*M := by
    unfold M
    omega
  change widthBound base extent H B ≤ 1024*M^2
  unfold widthBound
  nlinarith

private theorem sum_bound {α : Type} (rows : List α) (size : α → ℕ) (limit : ℕ)
    (fits : ∀ row ∈ rows, size row ≤ limit) :
    (rows.map size).sum ≤ rows.length*limit := by
  induction rows with
  | nil => simp
  | cons head tail ih =>
    have first := fits head (List.mem_cons_self ..)
    have rest := ih (fun r h => fits r (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem script_size (extent : Bits) (parts : List Part) :
    let script := generate extent parts
    PreparedPayloadTrieCommands.scriptSize script.commands ≤ total parts*(2*width extent parts+1) := by
  let script := generate extent parts
  let W := width extent parts
  obtain ⟨_,length,_,entries⟩ := PreparedPayloadTrieArrayBatch.generate_bounds extent parts
  have each (row : PayloadTrieCommands.Command) (member : row ∈ script.commands) :
      PreparedPayloadTrieCommands.sizeOfCommand row ≤ 2*W+1 := by
    have operand := entries row member
    cases row with
    | copy a b =>
      change a.length ≤ W ∧ b.length ≤ W at operand
      change a.length+b.length+1 ≤ 2*W+1
      omega
    | write a b =>
      change a.length ≤ W ∧ b.length ≤ W at operand
      change b.length+a.length+1 ≤ 2*W+1
      omega
  have all := sum_bound script.commands PreparedPayloadTrieCommands.sizeOfCommand (2*W+1) each
  change script.commands.length = total parts at length
  rw [length] at all
  exact all

theorem script_budgets (typed : BinaryPayloadTrie.Store) (parts : List Part) :
    let plan := generate typed.next parts
    PayloadTrieReserveCommandProgram.stepBudget typed plan.commands plan.count ≤
      PreparedPayloadTrieArrayBatch.instructionBound typed.next parts ∧
    PayloadTrieReserveCommandProgram.cellBudget typed plan.commands plan.count ≤
      PreparedPayloadTrieArrayBatch.cellBound typed.next parts := by
  let legacy : BinaryPayloadStore.Store := ⟨typed.next,[]⟩
  let shadow := (BinaryPayloadTrie.ofStorePaid legacy).1
  have same : shadow.next = typed.next := by
    dsimp only [shadow]
    rw [(BinaryPayloadTrie.ofStorePaid_spec legacy).1]
    rfl
  let plan := generate typed.next parts
  have limits := (PreparedPayloadTrieArrayBatch.budgets legacy parts).2.2
  change PayloadTrieReserveCommandProgram.stepBudget shadow (generate shadow.next parts).commands
      (generate shadow.next parts).count ≤ PreparedPayloadTrieArrayBatch.instructionBound typed.next parts ∧
    PayloadTrieReserveCommandProgram.cellBudget shadow (generate shadow.next parts).commands
      (generate shadow.next parts).count ≤ PreparedPayloadTrieArrayBatch.cellBound typed.next parts at limits
  rw [same] at limits
  have time : PayloadTrieReserveCommandProgram.stepBudget shadow plan.commands plan.count =
      PayloadTrieReserveCommandProgram.stepBudget typed plan.commands plan.count := by
    simp only [PayloadTrieReserveCommandProgram.stepBudget,BinaryPayloadTrie.allocate,same]
  have space : PayloadTrieReserveCommandProgram.cellBudget shadow plan.commands plan.count =
      PayloadTrieReserveCommandProgram.cellBudget typed plan.commands plan.count := by
    simp only [PayloadTrieReserveCommandProgram.cellBudget,BinaryPayloadTrie.allocate,same]
  change PayloadTrieReserveCommandProgram.stepBudget shadow plan.commands plan.count ≤ _ ∧
    PayloadTrieReserveCommandProgram.cellBudget shadow plan.commands plan.count ≤ _ at limits
  rwa [time,space] at limits

def freshBound (base extent H B : ℕ) : ℕ :=
  let D := 3*H+11
  let W := widthBound base extent H B
  6*(base+3*H+10)+3+7*(D*(2*W+1))+4*D+2+2*(extent+2*D)+3+W+D*(6*W+7)

def instructionBound (base extent H B : ℕ) : ℕ :=
  let D := 3*H+11
  let W := widthBound base extent H B
  200*(extent+2*D+2)^2+D*(56*W+54)+7

set_option maxHeartbeats 800000 in
theorem allocation_bounds (typed : BinaryPayloadTrie.Store) (cache : CachedReferenceHeap.Store)
    (cell : Cell Bits) (base : Bits) {H B : ℕ} (count : cache.cells.size ≤ H)
    (cells : ImmutableReferenceSimulation.Heap.Bounded B cache.cells.toList) (item : cell.Bounded B) :
    let input := parts cache cell base
    let plan := generate typed.next input
    6*AddressedCachedHeapOperands.keyWidth base cache.cells.size+3+AddressedArrayContinuation.cells plan+
      PayloadTrieReserveCommandProgram.cellBudget typed plan.commands plan.count ≤
        freshBound base.length typed.next.length H B ∧
    PayloadTrieReserveCommandProgram.stepBudget typed plan.commands plan.count ≤
        instructionBound base.length typed.next.length H B := by
  let input := parts cache cell base
  let plan := generate typed.next input
  let D := 3*H+11
  let W := widthBound base.length typed.next.length H B
  have totalFit : total input ≤ D := by
    rw [show total input = 3*cache.cells.size+11 from span cache cell base]
    unfold D
    omega
  have widthFit : width typed.next input ≤ W := width_bound cache cell base typed.next count cells item
  have sizeFit : plan.count.length ≤ 2*D :=
    (PreparedPayloadTrieArrayBatch.generate_bounds typed.next input).1.trans (Nat.mul_le_mul_left 2 totalFit)
  have eachSize : PreparedPayloadTrieCommands.scriptSize plan.commands ≤ D*(2*W+1) := by
    apply (script_size typed.next input).trans
    gcongr
  have key : AddressedCachedHeapOperands.keyWidth base cache.cells.size ≤ base.length+3*H+10 := by
    have bits := (size_le_value cache.cells.size).trans count
    unfold AddressedCachedHeapOperands.keyWidth
    omega
  obtain ⟨time,space⟩ := script_budgets typed input
  have room : PayloadTrieReserveCommandProgram.cellBudget typed plan.commands plan.count ≤
      2*(typed.next.length+2*D)+3+W+D*(6*W+7) := by
    apply space.trans
    unfold PreparedPayloadTrieArrayBatch.cellBound
    gcongr
  have spanFee : PayloadTrieReserveCommandProgram.stepBudget typed plan.commands plan.count ≤
      instructionBound base.length typed.next.length H B := by
    apply time.trans
    unfold PreparedPayloadTrieArrayBatch.instructionBound instructionBound
    change 200*(typed.next.length+2*total input+2)^2+total input*(56*width typed.next input+54)+7 ≤
      200*(typed.next.length+2*D+2)^2+D*(56*W+54)+7
    gcongr
  refine ⟨?_,spanFee⟩
  change 6*AddressedCachedHeapOperands.keyWidth base cache.cells.size+3+
    (7*PreparedPayloadTrieCommands.scriptSize plan.commands+2*plan.count.length+2)+
    PayloadTrieReserveCommandProgram.cellBudget typed plan.commands plan.count ≤
      6*(base.length+3*H+10)+3+7*(D*(2*W+1))+4*D+2+2*(typed.next.length+2*D)+3+W+D*(6*W+7)
  omega

theorem fresh_poly (base extent H B : ℕ) :
    freshBound base extent H B ≤ 100000*(base+extent+H+B+10)^3 := by
  let M := base+extent+H+B+10
  have pos : 1 ≤ M := by unfold M; omega
  have key : base+3*H+10 ≤ 3*M := by unfold M; omega
  have total : 3*H+11 ≤ 4*M := by unfold M; omega
  have extentFit : extent ≤ M := by unfold M; omega
  have width := width_poly base extent H B
  change widthBound base extent H B ≤ 1024*M^2 at width
  have sq : M^2 ≤ M^3 := Nat.pow_le_pow_right pos (by decide)
  have linear : M ≤ M^3 := by simpa using (Nat.pow_le_pow_right pos (by decide : 1 ≤ 3))
  change freshBound base extent H B ≤ 100000*M^3
  calc
    _ ≤ 6*(3*M)+3+7*((4*M)*(2*(1024*M^2)+1))+4*(4*M)+2+
        2*(M+2*(4*M))+3+1024*M^2+(4*M)*(6*(1024*M^2)+7) := by
      unfold freshBound
      dsimp only
      gcongr
    _ ≤ _ := by nlinarith

theorem instructions_poly (base extent H B : ℕ) :
    instructionBound base extent H B ≤ 400000*(base+extent+H+B+10)^3 := by
  let M := base+extent+H+B+10
  have pos : 1 ≤ M := by unfold M; omega
  have extentFit : extent ≤ M := by unfold M; omega
  have total : 3*H+11 ≤ 4*M := by unfold M; omega
  have width := width_poly base extent H B
  change widthBound base extent H B ≤ 1024*M^2 at width
  have sq : M^2 ≤ M^3 := Nat.pow_le_pow_right pos (by decide)
  have linear : M ≤ M^3 := by simpa using (Nat.pow_le_pow_right pos (by decide : 1 ≤ 3))
  change instructionBound base extent H B ≤ 400000*M^3
  calc
    _ ≤ 200*(M+2*(4*M)+2)^2+(4*M)*(56*(1024*M^2)+54)+7 := by
      unfold instructionBound
      dsimp only
      gcongr
    _ ≤ _ := by nlinarith

theorem fuel_poly (typed : BinaryPayloadTrie.Store) (cache : CachedReferenceHeap.Store)
    (cell : Cell Bits) (base : Bits) {H B : ℕ} (count : cache.cells.size ≤ H)
    (cells : ImmutableReferenceSimulation.Heap.Bounded B cache.cells.toList) (item : cell.Bounded B) :
    let M := base.length+typed.next.length+H+B+10
    (AddressedCachedAllocation.fuelPlan typed.next (generate typed.next (parts cache cell base))).1 ≤
      400000*M^3 := by
  let M := base.length+typed.next.length+H+B+10
  let input := parts cache cell base
  let plan := generate typed.next input
  let W := width typed.next input
  let K := typed.next.length+plan.count.length+1
  have pos : 1 ≤ M := by unfold M; omega
  have countFit : total input ≤ 4*M := by
    rw [show total input = 3*cache.cells.size+11 from span cache cell base]
    unfold M
    omega
  obtain ⟨digits,size,_,within⟩ := PreparedPayloadTrieArrayBatch.generate_bounds typed.next input
  have kFit : K ≤ 9*M+1 := by
    change plan.count.length ≤ 2*total input at digits
    have near : typed.next.length ≤ M := by unfold M; omega
    unfold K
    omega
  have entryFit : W ≤ 1024*M^2 :=
    (width_bound cache cell base typed.next count cells item).trans (width_poly _ _ _ _)
  have rowsFit : plan.commands.length ≤ 4*M := size.le.trans countFit
  have fuel := AddressedCachedAllocation.fuelPlan_bound typed.next plan W within
  have sq : M^2 ≤ M^3 := Nat.pow_le_pow_right pos (by decide)
  have linear : M ≤ M^3 := by simpa using (Nat.pow_le_pow_right pos (by decide : 1 ≤ 3))
  change (AddressedCachedAllocation.fuelPlan typed.next plan).1 ≤ 400000*M^3
  calc
    _ ≤ 200*(K+1)^2+6+plan.commands.length*(40*W+16*K+54)+1 := fuel
    _ ≤ 200*((9*M+1)+1)^2+6+(4*M)*(40*(1024*M^2)+16*(9*M+1)+54)+1 := by gcongr
    _ ≤ _ := by nlinarith

end DirectedFlowCutGap.AddressedCachedAppendBudget
