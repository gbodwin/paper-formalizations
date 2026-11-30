import DirectedFlowCutGap.AddressedCompactResourcePolynomial

/-! Install a packed input heap in the compact addressed machine. A fixed
four-slot table appends each literal cell. Pair operands are copied into
registers and retained with their original spelling. -/
namespace DirectedFlowCutGap.AddressedCompactPackedImport

open BinaryArithmetic ImmutableReferenceSimulation
open EncodedSequenceAccess (copyBits copyBits_spec)
open AddressedCachedController (Machine)
open AddressedCompactController (Represents RepresentsStore ExtentWidth stepCells stepWork stepCells_mono stepWork_mono)
open AddressedCachedBootstrap (emptyState empty_bounded)
open AddressedCompactExecution (start start_spec start_extent start_records start_cost)
open AddressedCompactResourcePolynomial (recordLimit runLimit recordLimit_nat runLimit_nat)

private def program : Program 4 := fun pc =>
  match pc.val with
  | 0 => .make .r3 .nil 0
  | 1 => .make .r3 (.flag false) 1
  | 2 => .make .r3 (.flag true) 2
  | _ => .make .r3 (.pair .r0 .r1) 3

private def packet : Cell Bits → Fin 4 × Registers Bits
  | .nil => (0,⟨[],[],[],[]⟩)
  | .flag false => (1,⟨[],[],[],[]⟩)
  | .flag true => (2,⟨[],[],[],[]⟩)
  | .pair left right => (3,⟨left,right,[],[]⟩)

private def recipe : Cell Bits → Recipe
  | .nil => .nil
  | .flag b => .flag b
  | .pair _ _ => .pair .r0 .r1

private theorem packet_code (c : Cell Bits) :
    program (packet c).1 = .make .r3 (recipe c) (packet c).1 ∧
      (recipe c).cell (packet c).2 = c := by
  cases c with
  | nil => exact ⟨rfl,rfl⟩
  | flag bit => cases bit <;> exact ⟨rfl,rfl⟩
  | pair left right => exact ⟨rfl,rfl⟩

private theorem packet_fits {B : ℕ} {c : Cell Bits} (fits : c.Bounded B) :
    (packet c).2.All (fun a => a.length ≤ B) := by
  cases c with
  | nil => simp [packet,Registers.All]
  | flag bit => cases bit <;> simp [packet,Registers.All]
  | pair left right => simpa [packet,Registers.All,Cell.Bounded] using fits

private def appendOne (m : Machine 4) (c : Cell Bits) : Option (Machine 4 × ℕ) :=
  let p := packet c
  let regs := copyRegisters p.2
  let loaded := {m with registers := regs.1, pc := p.1}
  (AddressedCompactController.tick program loaded).map fun actual =>
    (actual.state,actual.operations+regs.2+8)

set_option maxHeartbeats 700000 in
private theorem appendOne_spec {H B E : ℕ} (m : Machine 4) (s : BitState 4) (cell : Cell Bits)
    (related : Represents m s) (bounded : s.Bounded H B) (extent : ExtentWidth m E)
    (base : m.base.length ≤ 0) (fits : cell.Bounded B) :
    ∃ actual out, appendOne m cell = some actual ∧ Represents actual.1 out ∧
      out.heap = s.heap++[cell] ∧ out.source = s.source ∧ out.Bounded (H+1) (B+1) ∧
      actual.1.base=m.base ∧ ExtentWidth actual.1 (E+3) ∧
      actual.1.physical.records ≤ m.physical.records+stepCells 0 E H B ∧
      actual.2 ≤ stepWork 4 m.physical.records 0 E H B+20*(B+1)+8 := by
  let args := copyRegisters (packet cell).2
  let before := {s with registers := args.1, pc := (packet cell).1}
  let input := {m with registers := args.1, pc := (packet cell).1}
  have origin : Represents input before := ⟨related.store,related.dense,related.next,rfl,related.stack,rfl,related.tape⟩
  have argsFit : args.1.All (fun a => a.length ≤ B) := by
    unfold args
    rw [copyRegisters_value]
    exact packet_fits fits
  have bound : before.Bounded H B :=
    ⟨bounded.1,bounded.2.1,bounded.2.2.1,argsFit,bounded.2.2.2.2⟩
  have code := packet_code cell
  let result := allocate before .r3 cell (packet cell).1
  have expected : ImmutableReferenceSimulation.tick program before = some result := by
    have which : program before.pc = .make .r3 (recipe cell) (packet cell).1 := code.1
    simp only [ImmutableReferenceSimulation.tick,which,result]
    change some (allocate before .r3 ((recipe cell).cell args.1) (packet cell).1) =
      some (allocate before .r3 cell (packet cell).1)
    unfold args
    rw [copyRegisters_value,code.2]
  obtain ⟨step,_,executed,seen,_⟩ := AddressedCompactController.tick_spec program input before origin
  rw [expected] at seen
  obtain ⟨meter,observed,fixed,finalExtent,space,work⟩ :=
    AddressedCompactController.tick_metered program input before origin bound extent base
      (P:=m.physical.records) le_rfl
  have equal := Option.some.inj (observed.symm.trans executed)
  subst meter
  refine ⟨(step.state,step.operations+args.2+8),result.state,?_,seen.2.2,?_,rfl,?_,fixed,finalExtent,space,?_⟩
  · simp only [appendOne,args,input,executed,Option.map_some]
  · exact appendCell_value s.heap cell
  · exact allocate_bounded bound fits _ _ _
  · exact Nat.add_le_add_right (Nat.add_le_add work (copyRegisters_bound (packet_fits fits))) 8

private def appendCells : List (Cell Bits) → Machine 4 → Option (Machine 4 × ℕ)
  | [],m => some (m,4)
  | cell::tail,m => (appendOne m cell).bind fun first =>
      (appendCells tail first.1).map fun rest => (rest.1,first.2+rest.2+8)

set_option maxHeartbeats 1000000 in
private theorem appendCells_spec {H B P E H' B' E' : ℕ} (cells : List (Cell Bits))
    (m : Machine 4) (s : BitState 4) (related : Represents m s) (bounded : s.Bounded H B)
    (extent : ExtentWidth m E) (base : m.base.length ≤ 0) (fits : Heap.Bounded B cells)
    (Hcap : H+cells.length ≤ H') (Bcap : B+cells.length ≤ B')
    (Ecap : E+cells.length*3 ≤ E')
    (Pcap : m.physical.records+cells.length*stepCells 0 E' H' B' ≤ P) :
    ∃ actual out, appendCells cells m = some actual ∧ Represents actual.1 out ∧
      out.heap = s.heap++cells ∧ out.source = s.source ∧ out.Bounded H' B' ∧
      actual.1.base=m.base ∧ ExtentWidth actual.1 E' ∧ actual.1.physical.records ≤ P ∧
      actual.2 ≤ cells.length*(stepWork 4 P 0 E' H' B'+20*(B'+1)+16)+4 := by
  induction cells generalizing H B E m s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,Nat.zero_mul] at Hcap Bcap Ecap Pcap
    exact ⟨(m,4),s,rfl,related,by simp,rfl,bounded.mono Hcap Bcap,rfl,extent.mono Ecap,Pcap,by simp⟩
  | cons cell tail ih =>
    have hH : H ≤ H' := (Nat.le_add_right _ _).trans Hcap
    have hB : B ≤ B' := (Nat.le_add_right _ _).trans Bcap
    have hE : E ≤ E' := (Nat.le_add_right _ _).trans Ecap
    have hP : m.physical.records ≤ P := (Nat.le_add_right _ _).trans Pcap
    obtain ⟨first,middle,advanced,kept,heap,tape,next,fixed,stored,records,paid⟩ :=
      appendOne_spec m s cell related bounded extent base (fits cell List.mem_cons_self)
    have remainingH : H+1+tail.length ≤ H' := by simp only [List.length_cons] at Hcap; omega
    have remainingB : B+1+tail.length ≤ B' := by simp only [List.length_cons] at Bcap; omega
    have remainingE : E+3+tail.length*3 ≤ E' := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at Ecap
      omega
    have remainingP : first.1.physical.records+tail.length*stepCells 0 E' H' B' ≤ P := by
      have moved := records.trans (Nat.add_le_add_left (stepCells_mono (le_refl 0) hE hH hB) _)
      have total := Nat.add_le_add_right moved (tail.length*stepCells 0 E' H' B')
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at Pcap
      exact total.trans (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Pcap)
    have tailFits : Heap.Bounded (B+1) tail := by
      intro c seen
      exact (fits c (List.mem_cons_of_mem _ seen)).mono (Nat.le_succ _)
    obtain ⟨last,out,finished,rel,finalHeap,finalTape,finalBound,finalBase,finalExtent,finalSpace,finalPaid⟩ :=
      ih first.1 middle kept next stored (fixed ▸ base) tailFits remainingH remainingB remainingE remainingP
    refine ⟨(last.1,first.2+last.2+8),out,?_,rel,?_,finalTape.trans tape,finalBound,finalBase.trans fixed,finalExtent,finalSpace,?_⟩
    · simp only [appendCells,advanced,Option.bind_some,finished,Option.map_some]
    · rw [finalHeap,heap,List.append_assoc,List.singleton_append]
    · let per := stepWork 4 P 0 E' H' B'+20*(B'+1)
      have compare : first.2 ≤ per+8 := paid.trans
        (Nat.add_le_add_right (Nat.add_le_add (stepWork_mono hP (le_refl 0) hE hH hB)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right hB 1))) 8)
      change last.2 ≤ tail.length*(per+16)+4 at finalPaid
      change first.2+last.2+8 ≤ (tail.length+1)*(per+16)+4
      rw [Nat.add_mul,Nat.one_mul]
      omega

def loadedExtent (size : ℕ) : ℕ := 3*(size+1)

def startupRecords : ℕ := (start (0 : Fin 1) []).1.physical.records

def loadedRecords (size width : ℕ) : ℕ := recordLimit startupRecords 0 0 1 width size

def importBudget {R : Type*} [Semiring R] (startup initialRecords size width : R) : R :=
  startup+runLimit 4 initialRecords 0 0 1 width size+
    (size*(20*(width+size+1)+16)+4)+(24*(width+1)+16)

/-- Install a stack-free packed entry, retaining its exact logical references. -/
def load {C : ℕ} (packed : BitState C) : Option (Machine C × ℕ) :=
  let initial := start (0 : Fin 4) packed.source
  (appendCells packed.heap initial.1).map fun actual =>
    let registers := copyRegisters packed.registers
    let next := copyBits packed.next
    (⟨actual.1.physical,actual.1.base,next.1,registers.1,[],packed.pc⟩,
      initial.2+actual.2+registers.2+next.2+12)

attribute [local irreducible] AddressedCompactExecution.start AddressedCompactController.stepWork in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 650000 in
theorem load_spec {C H B : ℕ} (packed : BitState C) (bounds : packed.Bounded H B)
    (quiet : packed.stack = []) (dense : value packed.next=packed.heap.length) :
    ∃ actual, load packed = some actual ∧ Represents actual.1 packed ∧
      actual.1.base.length ≤ 0 ∧ ExtentWidth actual.1 (loadedExtent packed.heap.length) ∧
      actual.1.physical.records ≤ loadedRecords packed.heap.length B ∧
      actual.2 ≤ importBudget (start (0 : Fin 1) []).2 startupRecords packed.heap.length B := by
  let tape := packed.source
  let initial := start (0 : Fin 4) tape
  let base := emptyState (0 : Fin 4) tape
  let n := packed.heap.length
  have startRep := start_spec (0 : Fin 4) tape
  have startExtent := start_extent (0 : Fin 4) tape
  have startBase : initial.1.base.length ≤ 0 := by
    unfold initial start
    exact le_rfl
  have startBound : base.Bounded 1 B :=
    (empty_bounded (0 : Fin 4) tape).mono le_rfl (Nat.zero_le B)
  have hE : 0+n*3 ≤ loadedExtent n := by unfold loadedExtent; omega
  have hP : initial.1.physical.records+n*stepCells 0 (loadedExtent n) (1+n) (B+n) ≤ loadedRecords n B := by
    have fixed : initial.1.physical.records=startupRecords := start_records (0 : Fin 4) tape
    rw [fixed,loadedRecords,recordLimit_nat,Nat.zero_add,loadedExtent]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) _
  obtain ⟨done,out,ran,rel,heap,rest,_,fixedBase,extent,space,paid⟩ :=
    appendCells_spec packed.heap initial.1 base startRep startBound startExtent startBase bounds.2.2.1
      (le_refl (1+n)) (le_refl (B+n)) hE hP
  let regs := copyRegisters packed.registers
  let next := copyBits packed.next
  let finished : Machine C := ⟨done.1.physical,done.1.base,next.1,regs.1,[],packed.pc⟩
  have store : RepresentsStore finished.physical finished.base packed.heap := by
    have equality : out.heap = packed.heap := by simpa only [base,emptyState,List.nil_append] using heap
    exact equality ▸ rel.store
  have tape_kept : finished.physical.source = packed.source := rel.tape.trans rest
  refine ⟨(finished,initial.2+done.2+regs.2+next.2+12),?_,
    ⟨store,dense,(copyBits_spec _).1,copyRegisters_value _,quiet.symm,rfl,tape_kept⟩,
    fixedBase ▸ startBase,extent,space,?_⟩
  · simp only [load,initial,tape,ran,Option.map_some,finished,regs,next]
  · have fixed : initial.2 = (start (0 : Fin 1) []).2 := start_cost (0 : Fin 4) tape
    have regFee : regs.2 ≤ 20*(B+1) := copyRegisters_bound bounds.2.2.2.1
    have nextFee : next.2 ≤ 4*B+1 := by
      rw [show next.2 = 4*packed.next.length+1 from (copyBits_spec _).2]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ bounds.2.1) 1
    let per := stepWork 4 (loadedRecords n B) 0 (loadedExtent n) (1+n) (B+n)
    let copyFee := 20*(B+n+1)+16
    let limit := runLimit 4 startupRecords 0 0 1 B n
    have storageFee : done.2 ≤ n*(per+copyFee)+4 := by
      simpa only [per,copyFee,Nat.add_assoc] using paid
    have stepFees : n*per ≤ limit := by
      unfold limit
      rw [runLimit_nat,Nat.zero_add]
      change n*per ≤ (n+1)*(per+12)
      exact Nat.mul_le_mul (Nat.le_succ n) (Nat.le_add_right per 12)
    rw [Nat.mul_add] at storageFee
    change initial.2+done.2+regs.2+next.2+12 ≤
      (start (0 : Fin 1) []).2+limit+(n*copyFee+4)+(24*(B+1)+16)
    omega

open Polynomial in
theorem importBudget_eval (startup initialRecords size width : Polynomial ℕ) (x : ℕ) :
    (importBudget startup initialRecords size width).eval x=
      importBudget (startup.eval x) (initialRecords.eval x) (size.eval x) (width.eval x) := by
  simp only [importBudget,AddressedCompactResourcePolynomial.runLimit_eval,
    eval_add,eval_mul,eval_zero,eval_one,eval_ofNat]

end DirectedFlowCutGap.AddressedCompactPackedImport
