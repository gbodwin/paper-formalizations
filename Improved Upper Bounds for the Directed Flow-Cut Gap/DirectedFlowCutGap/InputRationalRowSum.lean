import DirectedFlowCutGap.SourceRowAcceptanceProgram
import DirectedFlowCutGap.CanonicalRationalSum
import DirectedFlowCutGap.HeapFramedWordEmit
import DirectedFlowCutGap.HeapPairEmit
import DirectedFlowCutGap.AddressedCachedHeapAppend
import DirectedFlowCutGap.AddressedExecutionReadback
import DirectedFlowCutGap.PhysicalCoverAccess

/-! Validate a source row, compute its canonical rational sum, and emit
both exact fields with independent word framing. -/
namespace DirectedFlowCutGap.InputRationalRowSum

open BinaryArithmetic ImmutableReferenceSimulation ImmutableReferenceTerminal BooleanTableRead
open BinaryRational (Fraction StoredBounded)
open PackedBooleanConstructor (boolList_extend lookup_extend)
open CanonicalRationalSum (StoredList)
open PhysicalCoverAccess (Read)

private def readLabel (q : Fin 60) : Fin 243 := ⟨q.val,by omega⟩
private def sumLabel (q : Fin 158) : Fin 243 := ⟨q.val+60,by omega⟩
private def numLabel (q : Fin 12) : Fin 243 := ⟨q.val+218,by omega⟩
private def denLabel (q : Fin 12) : Fin 243 := ⟨q.val+230,by omega⟩

def program : Program 243 := fun pc =>
  if pc.val=58 then .move .r0 .r0 216
  else if pc.val=217 then .field .r0 .r3 false 242
  else if pc.val=229 then .move .r0 .r1 230
  else if pc.val=242 then .field .r1 .r3 true 218
  else if h : pc.val<60 then
    ReferenceProgramLabels.instruction readLabel (SourceRowAcceptanceProgram.program ⟨pc.val,h⟩)
  else if h : pc.val<218 then
    ReferenceProgramLabels.instruction sumLabel (CanonicalRationalSum.program ⟨pc.val-60,by omega⟩)
  else if h : pc.val<230 then
    ReferenceProgramLabels.instruction numLabel (HeapFramedWordEmit.program ⟨pc.val-218,by omega⟩)
  else if h : pc.val<242 then
    ReferenceProgramLabels.instruction denLabel (HeapFramedWordEmit.program ⟨pc.val-230,by omega⟩)
  else .halt

private theorem read_slots (q : Fin 60) (active : SourceRowAcceptanceProgram.program q≠.halt) :
    program (readLabel q)=ReferenceProgramLabels.instruction readLabel (SourceRowAcceptanceProgram.program q) := by
  have last : q.val≠58 := fun h => active (show SourceRowAcceptanceProgram.program q=.halt by
    rw [show q=58 from Fin.ext h]; rfl)
  simp [program,readLabel,last,q.isLt,show q.val≠217 by omega,show q.val≠229 by omega,show q.val≠242 by omega]

private theorem sum_slots (q : Fin 158) (active : CanonicalRationalSum.program q≠.halt) :
    program (sumLabel q)=ReferenceProgramLabels.instruction sumLabel (CanonicalRationalSum.program q) := by
  have last : q.val+60≠217 := fun h => active (show CanonicalRationalSum.program q=.halt by
    rw [show q=157 from Fin.ext (by omega)]; rfl)
  simp [program,sumLabel,last,show q.val+60≠58 by omega,show q.val+60≠229 by omega,show q.val+60≠242 by omega,
    show ¬q.val+60<60 by omega,show q.val+60<218 by omega]

private theorem num_slots (q : Fin 12) (active : HeapFramedWordEmit.program q≠.halt) :
    program (numLabel q)=ReferenceProgramLabels.instruction numLabel (HeapFramedWordEmit.program q) := by
  have last : q.val+218≠229 := fun h => active (show HeapFramedWordEmit.program q=.halt by
    rw [show q=11 from Fin.ext (by omega)]; rfl)
  simp [program,numLabel,last,show q.val+218≠58 by omega,show q.val+218≠217 by omega,show q.val+218≠242 by omega,
    show ¬q.val+218<60 by omega,show ¬q.val+218<218 by omega,show q.val+218<230 by omega]

private theorem den_slots (q : Fin 12) :
    program (denLabel q)=ReferenceProgramLabels.instruction denLabel (HeapFramedWordEmit.program q) := by
  simp [program,denLabel,show q.val+230≠58 by omega,show q.val+230≠217 by omega,
    show q.val+230≠229 by omega,show q.val+230≠242 by omega,
    show ¬q.val+230<60 by omega,show ¬q.val+230<218 by omega,show ¬q.val+230<230 by omega,
    show q.val+230<242 by omega]

private def fields (row : List Fraction) : List (Bits × Bits) :=
  row.map fun f => (f.num,f.den)

private abbrev total (row : List Fraction) : Fraction := (BinaryFractionalRows.sum row).1

def encode (row : List Fraction) : Bits := SourceRowTableProgram.encode (fields row)

def payload (x : Fraction) : Bits :=
  SelfDelimitedWordProgram.encode x.num++SelfDelimitedWordProgram.encode x.den

def instructions (row : List Fraction) : ℕ :=
  SourceRowAcceptanceProgram.instructions (fields row)+(1+CanonicalRationalSum.steps row)+
    6*((total row).num.length+(total row).den.length)+16

private def state (heap : NaturalHeap) (next a b c d : ℕ) (source : Bits) (pc : Fin 243) :
    NaturalState 243 := ⟨heap,next,⟨a,b,c,d⟩,[],pc,source⟩

def initial (source : Bits) : BitState 243 := ⟨[],[],⟨[],[],[],[]⟩,[],56,source⟩

private theorem stored_table {heap : NaturalHeap} {root : ℕ} (row : List Fraction)
    (table : WordPairTableRead.Table heap root (fields row)) : StoredList heap root row := by
  induction row generalizing root with
  | nil =>
    cases table with
    | nil found => exact .nil found
  | cons field rest ih =>
    change WordPairTableRead.Table heap root ((field.num,field.den)::fields rest) at table
    cases table with
    | cons link pair num den tail => exact .cons link ⟨_,_,pair,num,den⟩ (ih tail)

private theorem rows_accepted (row : List Fraction) : RowTableValidationProgram.reject (fields row)=false := by
  apply (RowTableValidationProgram.accepted_iff _).mpr
  intro words found
  obtain ⟨field,_,rfl⟩ := List.mem_map.mp found
  exact field.den_pos

private theorem first_read (row : List Fraction) (suffix : Bits) :
    ∃ heap next a b c d, NaturalRun program (SourceRowAcceptanceProgram.instructions (fields row))
      (eraseState (initial (encode row++suffix))) ((encode row).map Event.request)
      (state heap next a b c d suffix 58) ∧ StoredList heap a row ∧ next=heap.length := by
  obtain ⟨out,ran,table,_,pc,source,stack,_,dense,_⟩ := SourceRowAcceptanceProgram.accept_high (fields row) suffix
  have accepted : out.pc=58 := by simpa [rows_accepted] using pc
  have mapped := ReferenceProgramLabels.run readLabel SourceRowAcceptanceProgram.program program read_slots ran
  refine ⟨out.heap,out.next,out.registers.a,out.registers.b,out.registers.c,out.registers.d,?_,stored_table row table,dense⟩
  have start : ReferenceProgramLabels.state readLabel
      (eraseState (SourceRowAcceptanceProgram.initial (encode row++suffix))) =
      eraseState (initial (encode row++suffix)) := rfl
  have finish : ReferenceProgramLabels.state readLabel out =
      state out.heap out.next out.registers.a out.registers.b out.registers.c out.registers.d suffix 58 := by
    cases out with
    | mk heap next regs frames label source' =>
      change frames=[] at stack
      change label=58 at accepted
      change source'=suffix at source
      subst frames
      subst label
      subst source'
      cases regs
      rfl
  change NaturalRun program (SourceRowAcceptanceProgram.instructions (fields row))
    (ReferenceProgramLabels.state readLabel (eraseState (SourceRowAcceptanceProgram.initial (encode row++suffix))))
    ((encode row).map Event.request) (ReferenceProgramLabels.state readLabel out) at mapped
  rw [start,finish] at mapped
  exact mapped

set_option maxRecDepth 4096 in
theorem sum_high (row : List Fraction) (suffix : Bits) :
    ∃ out, NaturalRun program (instructions row) (eraseState (initial (encode row++suffix)))
        ((encode row).map Event.request++(payload (total row)).map Event.emit) out ∧
      out.source=suffix ∧ out.pc=241 ∧ tickNatural program out=none := by
  obtain ⟨heap,next,a,b,c,d,read,stored,dense⟩ := first_read row suffix
  have startSum : tickNatural program (state heap next a b c d suffix 58) =
      some ⟨state heap next a b c d suffix 216,[],0⟩ := rfl
  obtain ⟨extra,root,_,ran,ready⟩ := CanonicalRationalSum.sum_high
    (CanonicalRationalSum.state heap next a b c d [] suffix 156) rfl dense stored rfl
  let formed := heap++extra
  let count := next+extra.length
  have nextTicket : count=formed.length := by simp [count,formed,dense]
  have sum : NaturalRun program (1+CanonicalRationalSum.steps row)
      (state heap next a b c d suffix 216) [] (state formed count a b c root suffix 217) :=
    ReferenceProgramLabels.run sumLabel CanonicalRationalSum.program program sum_slots ran
  obtain ⟨num,den,head,repNum,repDen⟩ := ready
  change formed[root]? = some (.pair num den) at head
  have numerator : tickNatural program (state formed count a b c root suffix 217) =
      some ⟨state formed count num b c root suffix 242,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set,head]
  have denominator : tickNatural program (state formed count num b c root suffix 242) =
      some ⟨state formed count num den c root suffix 218,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set,head]
  obtain ⟨tailA,emitNum⟩ := HeapFramedWordEmit.emit repNum count den c root nextTicket [] suffix
  let leftHeap := formed++HeapFramedWordEmit.markers count
  have first : NaturalRun program (6*(total row).num.length+6)
      (state formed count num den c root suffix 218)
      ((SelfDelimitedWordProgram.encode (total row).num).map Event.emit)
      (state leftHeap (count+3) tailA den (count+1) (count+2) suffix 229) :=
    ReferenceProgramLabels.run numLabel HeapFramedWordEmit.program program num_slots emitNum
  have nextWord : tickNatural program (state leftHeap (count+3) tailA den (count+1) (count+2) suffix 229) =
      some ⟨state leftHeap (count+3) den den (count+1) (count+2) suffix 230,[],0⟩ := rfl
  have leftDense : count+3=leftHeap.length := by simp [leftHeap,HeapFramedWordEmit.markers,nextTicket]
  have denAfter : BoolList leftHeap den (total row).den := boolList_extend repDen (HeapFramedWordEmit.markers count)
  obtain ⟨tailB,emitDen⟩ := HeapFramedWordEmit.emit denAfter (count+3) den (count+1) (count+2) leftDense [] suffix
  let final := state (leftHeap++HeapFramedWordEmit.markers (count+3)) (count+3+3)
    tailB den (count+3+1) (count+3+2) suffix 241
  have second : NaturalRun program (6*(total row).den.length+6)
      (state leftHeap (count+3) den den (count+1) (count+2) suffix 230)
      ((SelfDelimitedWordProgram.encode (total row).den).map Event.emit) final :=
    ReferenceProgramLabels.run denLabel HeapFramedWordEmit.program program (fun q _ => den_slots q) emitDen
  have emitted := HeapPairEmit.run_append first (NaturalRun.step nextWord second)
  have ran := HeapPairEmit.run_append read (.step startSum
    (HeapPairEmit.run_append sum (.step numerator (.step denominator emitted))))
  have shape {t : ℕ} {trace : List Event}
      (observed : NaturalRun program t (eraseState (initial (encode row++suffix))) trace final)
      (steps : t=instructions row) (ordered : trace=(encode row).map Event.request++(payload (total row)).map Event.emit) :
      NaturalRun program (instructions row) (eraseState (initial (encode row++suffix)))
        ((encode row).map Event.request++(payload (total row)).map Event.emit) final := by
    rw [← steps,← ordered]
    exact observed
  refine ⟨final,shape ran ?_ ?_,rfl,rfl,rfl⟩
  · unfold instructions
    rw [Nat.mul_add]
    omega
  · simp only [payload,List.map_append,List.nil_append]

theorem sum_bit (row : List Fraction) (suffix : Bits) :
    ∃ charge out, Run program (instructions row) charge (initial (encode row++suffix))
        ((encode row).map Event.request++(payload (total row)).map Event.emit) out ∧
      out.source=suffix ∧ out.pc=241 ∧ (attempt program out).result=none ∧
      charge+(attempt program out).operations≤completeBound 243 1 0 (instructions row) := by
  obtain ⟨_,high,tape,pc,halt⟩ := sum_high row suffix
  have starts : (initial (encode row++suffix)).Bounded 1 0 := by
    simp [initial,State.Bounded,State.records,Registers.All,Heap.Bounded]
  obtain ⟨charge,out,run,erased,stop,paid,source⟩ := terminating_simulation starts high halt
  exact ⟨charge,out,run,source.trans tape,(congrArg State.pc erased).trans pc,stop,paid⟩

private def outputs : List Event → Bits × ℕ
  | [] => ([],0)
  | .request _::rest =>
    let later := outputs rest
    (later.1,later.2+1)
  | .emit bit::rest =>
    let later := outputs rest
    (bit::later.1,later.2)

private theorem outputs_emits (bits : Bits) : outputs (bits.map Event.emit) = (bits,0) := by
  induction bits with
  | nil => rfl
  | cons bit rest ih => simp only [List.map_cons,outputs,ih]

private theorem outputs_requests (source result : Bits) :
    outputs (source.map Event.request++result.map Event.emit) = (result,source.length) := by
  induction source with
  | nil => simpa only [List.map_nil,List.nil_append,List.length_nil] using outputs_emits result
  | cons bit rest ih => simp only [List.map_cons,List.cons_append,outputs,ih,List.length_cons]

private def sourceTail : ℕ → Bits → Option Bits
  | 0,source => some source
  | _+1,[] => none
  | n+1,_::rest => sourceTail n rest

private theorem sourceTail_exact (used suffix : Bits) : sourceTail used.length (used++suffix)=some suffix := by
  induction used with
  | nil => rfl
  | cons bit rest ih => simpa only [List.length_cons,List.cons_append,sourceTail] using ih

private def decodePrice (bits : Bits) : Option Fraction × ℕ :=
  match AddressedCachedHeapAppend.decodeCell (true::bits) with
  | some (.pair num framedDen) =>
    match AddressedCachedHeapAppend.decodeCell (true::framedDen) with
    | some (.pair den []) => BinaryRational.fromBits num den
    | _ => (none,4)
  | _ => (none,4)

private theorem decodePrice_spec (x : Fraction) :
    (decodePrice (payload x)).1=some x ∧ (decodePrice (payload x)).2≤12*(x.den.length+1) := by
  have left : AddressedCachedHeapAppend.decodeCell (true::payload x)=some (.pair x.num
      (SelfDelimitedWordProgram.encode x.den)) :=
    AddressedCachedHeapAppend.decode_encode (.pair x.num (SelfDelimitedWordProgram.encode x.den))
  have right : AddressedCachedHeapAppend.decodeCell (true::SelfDelimitedWordProgram.encode x.den)=
      some (.pair x.den []) := by
    simpa only [AddressedCachedHeapAppend.encodeCell,List.append_nil]
      using AddressedCachedHeapAppend.decode_encode (.pair x.den [])
  simp only [decodePrice,left,right]
  refine ⟨?_,BinaryRational.fromBits_charge ..⟩
  cases found : (BinaryRational.fromBits x.num x.den).1 with
  | none =>
    exact ((Nat.ne_of_gt x.den_pos) ((BinaryRational.fromBits_none ..).mp found)).elim
  | some q =>
    have exactFields := BinaryRational.fromBits_fields _ _ found
    congr 1
    cases q
    cases x
    simp_all

def observe (source : Bits) (fuel : ℕ) : Read (Fraction × Bits) :=
  match AddressedExecutionReadback.execute program fuel (initial source) with
  | none => (none,4)
  | some finished =>
    let payload := outputs finished.events
    let decoded := if finished.state.pc=241 then decodePrice payload.1 else (none,0)
    let answer := decoded.1.bind fun score => (sourceTail payload.2 source).map (score,·)
    (answer,finished.operations+32*finished.events.length+decoded.2+16)

private theorem paid_mono {steps fuel : ℕ} (enough : steps≤fuel) :
    completeBound 243 1 0 steps≤completeBound 243 1 0 fuel := by
  unfold completeBound runBound stepBound
  gcongr

set_option maxRecDepth 1024 in
theorem observe_exact (row : List Fraction) (suffix : Bits) (fuel : ℕ) (enough : instructions row≤fuel) :
    let result := observe (encode row++suffix) fuel
    result.1=some (total row,suffix) ∧ result.2≤completeBound 243 1 0 fuel+
      36*((encode row).length+(payload (total row)).length)+8*(fuel+1)+12*((total row).den.length+1)+16 := by
  obtain ⟨charge,out,run,_,pc,stop,paid⟩ := sum_bit row suffix
  have found := AddressedExecutionReadback.execute_exact run stop fuel enough
  obtain ⟨score,work⟩ := decodePrice_spec (total row)
  simp only [observe,found]
  rw [ite_eq_left pc]
  simp only [outputs_requests,score,Option.bind_some,sourceTail_exact,Option.map_some,
    List.length_append,List.length_map]
  refine ⟨trivial,?_⟩
  have h := paid.trans (paid_mono enough)
  omega

private theorem fields_bits (row : List Fraction) (width : ℕ)
    (fits : ∀ x ∈ row, StoredBounded x width) :
    SourceRowTableProgram.bits (fields row)≤row.length*(2*width) := by
  induction row with
  | nil => simp [fields,SourceRowTableProgram.bits]
  | cons x xs ih =>
    have lengths := fits x List.mem_cons_self
    have rest := ih (fun y member => fits y (List.mem_cons_of_mem _ member))
    simp only [fields,List.map_cons,SourceRowTableProgram.bits,List.length_cons,Nat.add_mul,Nat.one_mul]
    change SourceRowTableProgram.bits (List.map (fun f => (f.num,f.den)) xs)≤_ at rest
    exact (Nat.add_le_add (Nat.add_le_add lengths.1 lengths.2) rest).trans_eq (by omega)

private theorem packed_length (table : List (Bits × Bits)) :
    (SourceRowTableProgram.encode table).length=2*SourceRowTableProgram.bits table+3*table.length+1 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨_,_⟩ := entry
    simp only [SourceRowTableProgram.encode,List.length_cons,List.length_append,
      SelfDelimitedWordProgram.encode_length,SourceRowTableProgram.bits,ih]
    omega

private theorem fields_length (row : List Fraction) : (fields row).length=row.length :=
  List.length_map (fun f : Fraction => (f.num,f.den))

private theorem total_fits (row : List Fraction) {count width : ℕ} (short : row.length≤count)
    (fits : ∀ x ∈ row, StoredBounded x width) :
    StoredBounded (total row) (count*(width+1)+1) := by
  have widthOnSum := BinaryFractionalRows.sum_stored_bound row width
    (fun x present => BinaryFractionalRows.stored_raw_bound (fits x present))
  have expanded := Nat.add_le_add_right (Nat.mul_le_mul_right (width+1) short) 1
  exact ⟨widthOnSum.1.trans expanded,widthOnSum.2.trans expanded⟩

private def sumFuel {R : Type*} [Semiring R] (count width : R) : R :=
  count*(720000*((count+1)*(width+1)+1)^2+10)+7

def fuelBudget {R : Type*} [Semiring R] (count width : R) : R :=
  33*(2*count*width+count+1)+sumFuel count width+12*(count*(width+1)+1)+16

theorem enough_fuel (row : List Fraction) {count width : ℕ} (short : row.length≤count)
    (fits : ∀ x ∈ row, StoredBounded x width) : instructions row≤fuelBudget count width := by
  have storedBits := (fields_bits row width fits).trans (Nat.mul_le_mul_right (2*width) short)
  have source := SourceRowAcceptanceProgram.instructions_bound (fields row)
  rw [fields_length] at source
  have sum : 1+CanonicalRationalSum.steps row ≤ sumFuel count width := by
    refine (CanonicalRationalSum.steps_bound row width fits).trans ?_
    unfold CanonicalRationalSum.instructionBound sumFuel
    gcongr
  have twice : count*(2*width)=2*count*width := by ring
  rw [twice] at storedBits
  obtain ⟨num,den⟩ := total_fits row short fits
  unfold instructions fuelBudget
  omega

def observationBudget {R : Type*} [Semiring R] (count width : R) : R :=
  let fuel := fuelBudget count width
  let priceWidth := count*(width+1)+1
  387*fuel*(1+2*fuel+1)^2+387*(1+fuel+1)*(fuel+1)+
    36*(4*count*width+3*count+1+4*priceWidth+2)+8*(fuel+1)+12*(priceWidth+1)+16

open Polynomial in
theorem observationBudget_eval (count width : Polynomial ℕ) (size : ℕ) :
    (observationBudget count width).eval size = observationBudget (count.eval size) (width.eval size) := by
  simp only [observationBudget,fuelBudget,sumFuel,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

theorem observationBudget_mono {n N width W : ℕ} (rows : n≤N) (fields : width≤W) :
    observationBudget n width≤observationBudget N W := by
  simp only [observationBudget,fuelBudget,sumFuel]
  gcongr

private theorem compare_bounds {fuel count width initialSize outputSize denominator : ℕ}
    (isFuel : fuel=fuelBudget count width)
    (initialFits : initialSize≤4*count*width+3*count+1)
    (outputFits : outputSize≤4*(count*(width+1)+1)+2) (denFits : denominator≤count*(width+1)+1) :
    completeBound 243 1 0 fuel+36*(initialSize+outputSize)+8*(fuel+1)+12*(denominator+1)+16≤
      observationBudget count width := by
  have expanded (t : ℕ) : completeBound 243 1 0 t =
      387*t*(1+2*t+1)^2+387*(1+t+1)*(t+1) := by
    simp only [completeBound,runBound,stepBound,controlCost,Nat.add_zero,Nat.zero_add]
  have span : initialSize+outputSize ≤ 4*count*width+3*count+1+4*(count*(width+1)+1)+2 := by omega
  have dataFee := Nat.mul_le_mul_left 36 span
  have denomFee := Nat.mul_le_mul_left 12 (Nat.add_le_add_right denFits 1)
  simp only [expanded,isFuel,observationBudget]
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left dataFee _) _) denomFee) _

theorem observe_spec (row : List Fraction) (suffix : Bits) {count width : ℕ}
    (short : row.length≤count) (fits : ∀ x ∈ row, StoredBounded x width) :
    let result := observe (encode row++suffix) (fuelBudget count width)
    result.1=some (total row,suffix) ∧ result.2≤observationBudget count width := by
  obtain ⟨same,paid⟩ := observe_exact row suffix _ (enough_fuel row short fits)
  have fitsFields := (fields_bits row width fits).trans (Nat.mul_le_mul_right (2*width) short)
  have encoded : (encode row).length≤4*count*width+3*count+1 := by
    rw [encode,packed_length,fields_length]
    calc
      _ ≤ 2*(count*(2*width))+3*count+1 := by omega
      _ = _ := by ring
  obtain ⟨num,den⟩ := total_fits row short fits
  have emitted : (payload (total row)).length≤4*(count*(width+1)+1)+2 := by
    simp only [payload,List.length_append,SelfDelimitedWordProgram.encode_length]
    omega
  exact ⟨same,paid.trans (compare_bounds rfl encoded emitted den)⟩

end DirectedFlowCutGap.InputRationalRowSum
