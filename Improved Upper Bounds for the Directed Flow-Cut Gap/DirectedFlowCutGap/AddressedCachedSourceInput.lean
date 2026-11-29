import DirectedFlowCutGap.AddressedCachedTableRead
import DirectedFlowCutGap.ChargedSourceAssembly

/-! Compose addressed framing and retained-table readback with the original
typed vertex and edge input validation. -/
namespace DirectedFlowCutGap.AddressedCachedSourceInput

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine Represents RepresentsStore)
open AddressedCachedTableRead (Scan Keeps table table_spec row_count)

abbrev Tables := EncodedVertexInput.Table × EncodedVertexInput.Table × EncodedVertexInput.Table × Bits

def collect (frame : Machine 64) : Option (Scan Tables) :=
  let size := DirectNaturalView.decode frame.next
  let read := table frame.base size.1 size.1
  (read frame.physical frame.registers.a).bind fun costs =>
    (read costs.state frame.registers.b).bind fun matrix =>
      (read matrix.state frame.registers.d).map fun demands =>
        ⟨(costs.data,matrix.data,demands.data,demands.state.source),demands.state,
          size.2+costs.operations+matrix.operations+demands.operations+16⟩

set_option maxHeartbeats 650000 in
theorem collect_spec (frame : Machine 64) (logical : BitState 64)
    (represented : Represents frame logical) (dense : value logical.next = logical.heap.length)
    (costs matrix demands : EncodedVertexInput.Table)
    (hc : WordPairTableRead.Table (eraseState logical).heap (eraseState logical).registers.a costs)
    (hm : WordPairTableRead.Table (eraseState logical).heap (eraseState logical).registers.b matrix)
    (hd : WordPairTableRead.Table (eraseState logical).heap (eraseState logical).registers.d demands) :
    ∃ got, collect frame = some got ∧ got.data = (costs,matrix,demands,frame.physical.source) ∧
      Keeps frame.physical got.state ∧ RepresentsStore got.state frame.base logical.heap := by
  let decoded := DirectNaturalView.decode frame.next
  have size : decoded.1 = logical.heap.length := by
    dsimp only [decoded]
    rw [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,represented.next,dense]
  have width : logical.heap.length ≤ decoded.1 := size.ge
  have a : value frame.registers.a = (eraseState logical).registers.a :=
    congrArg (fun r : Registers Bits => value r.a) represented.registers
  have b : value frame.registers.b = (eraseState logical).registers.b :=
    congrArg (fun r : Registers Bits => value r.b) represented.registers
  have d : value frame.registers.d = (eraseState logical).registers.d :=
    congrArg (fun r : Registers Bits => value r.d) represented.registers
  obtain ⟨left,readLeft,getLeft,prefixLeft,readyMatrix⟩ :=
    table_spec hc frame.base decoded.1 width decoded.1 ((row_count hc).trans_le width)
      frame.physical frame.registers.a a represented.store
  obtain ⟨mid,readMiddle,getMiddle,prefixMiddle,readyDemands⟩ :=
    table_spec hm frame.base decoded.1 width decoded.1 ((row_count hm).trans_le width)
      left.state frame.registers.b b readyMatrix
  obtain ⟨last,readLast,getLast,prefixLast,readyOut⟩ :=
    table_spec hd frame.base decoded.1 width decoded.1 ((row_count hd).trans_le width)
      mid.state frame.registers.d d readyDemands
  have held := prefixLeft.trans (prefixMiddle.trans prefixLast)
  refine ⟨⟨(left.data,mid.data,last.data,last.state.source),last.state,
    decoded.2+left.operations+mid.operations+last.operations+16⟩,?_,?_,held,readyOut⟩
  · have unfoldSize : DirectNaturalView.decode frame.next = decoded := rfl
    simp only [collect,unfoldSize,readLeft,readMiddle,readLast,Option.bind_some,Option.map_some]
  · simp only [getLeft,getMiddle,getLast,held.tape]

private def collectFrames (framed : Option (Machine 64) × ℕ) : Option (Scan Tables) × ℕ :=
  let got := framed.1.bind collect
  (got,framed.2+(got.map Scan.operations).getD 0+8)

def tables (source : Bits) : Option (Scan Tables) × ℕ := collectFrames (AddressedRawSourceFraming.read source)

theorem tables_value (source : Bits) :
    (tables source).1.map Scan.data = EncodedVertexInput.readTables source := by
  cases reference : EncodedVertexInput.readTables source with
  | none =>
    have invalid : ¬ ∃ costs matrix demands suffix, source = PackingSourceInput.encode costs matrix demands++suffix := by
      rintro ⟨costs,matrix,demands,suffix,wire⟩
      simp only [wire,EncodedVertexInput.readTables_prefix,Option.some_ne_none] at reference
    have rejected := (AddressedRawSourceFraming.read_none source).2 invalid
    simp only [tables,collectFrames,rejected,Option.bind_none,Option.map_none]
  | some parsed =>
    obtain ⟨costs,matrix,demands,suffix⟩ := parsed
    have trace := ChargedSourceTables.tables_wire ((ChargedSourceTables.tables_value source).trans reference)
    obtain ⟨frame,logical,parsed,represented,rest,c,m,d,_,_,dense⟩ := AddressedRawSourceFraming.read_correct trace
    obtain ⟨got,ran,tuple,_,_⟩ := collect_spec frame logical represented dense costs matrix demands c m d
    simp only [tables,collectFrames,parsed,Option.bind_some,ran,Option.map_some,tuple,rest]

private def accepted {α : Type} (assemble : EncodedVertexInput.Table → EncodedVertexInput.Table →
    EncodedVertexInput.Table → PhysicalCoverAccess.Read α) : Tables → PhysicalCoverAccess.Read α
  | (costs,matrix,demands,suffix) =>
      if suffix.isEmpty then assemble costs matrix demands else PhysicalCoverAccess.Read.failure

private def assemble {α : Type} (build : EncodedVertexInput.Table → EncodedVertexInput.Table →
    EncodedVertexInput.Table → PhysicalCoverAccess.Read α) (source : Bits) : PhysicalCoverAccess.Read α :=
  let read := tables source
  let done := (read.1.map Scan.data).map (accepted build)
  (done.bind Prod.fst,read.2+(done.map Prod.snd).getD 0+8)

def vertex (source : Bits) : PhysicalCoverAccess.Read EncodedVertexInput.Input :=
  assemble ChargedSourceAssembly.vertexAssembly source

def edge (source : Bits) : PhysicalCoverAccess.Read (Σ n, EncodedEdgeInput.Input n) :=
  assemble ChargedSourceAssembly.edgeAssembly source

private theorem assemble_value {α : Type} (build : EncodedVertexInput.Table → EncodedVertexInput.Table →
    EncodedVertexInput.Table → PhysicalCoverAccess.Read α) (source : Bits) :
    (assemble build source).1 = (EncodedVertexInput.readTables source).bind (fun data => (accepted build data).1) := by
  simp only [assemble,tables_value,Option.bind_map]
  rfl

theorem vertex_value (source : Bits) : (vertex source).1 = EncodedVertexInput.parse source := by
  simp only [vertex,assemble_value,EncodedVertexInput.parse]
  congr 1
  funext data
  obtain ⟨costs,matrix,demands,suffix⟩ := data
  by_cases empty : suffix.isEmpty = true <;>
    simp [accepted,empty,PhysicalCoverAccess.Read.failure,ChargedSourceAssembly.vertexAssembly_value]

theorem edge_value (source : Bits) : (edge source).1 = EncodedEdgeInput.parse source := by
  simp only [edge,assemble_value,EncodedEdgeInput.parse]
  congr 1
  funext data
  obtain ⟨costs,matrix,demands,suffix⟩ := data
  by_cases empty : suffix.isEmpty = true <;>
    simp [accepted,empty,PhysicalCoverAccess.Read.failure,ChargedSourceAssembly.edgeAssembly_value]

open AddressedCachedController (ExtentWithin)
open AddressedCachedTableRead (tableQueries queryCells queryWork table_metered)

def collectionBudget (P E H B : ℕ) : ℕ :=
  let visits := tableQueries H H
  let limit := P+3*(visits*queryCells E B)
  16*(B+1)^2+3*(visits*queryWork limit E B)+16

set_option maxHeartbeats 1000000 in
theorem collect_paid {P E H B : ℕ} (frame : Machine 64) (logical : BitState 64)
    (represented : Represents frame logical) (dense : value logical.next = logical.heap.length)
    (costs matrix demands : EncodedVertexInput.Table)
    (hc : WordPairTableRead.Table (eraseState logical).heap (eraseState logical).registers.a costs)
    (hm : WordPairTableRead.Table (eraseState logical).heap (eraseState logical).registers.b matrix)
    (hd : WordPairTableRead.Table (eraseState logical).heap (eraseState logical).registers.d demands)
    (bounded : logical.Bounded H B) (phys : frame.physical.records ≤ P) (extent : ExtentWithin frame E) :
    ∃ got, collect frame = some got ∧ got.operations ≤ collectionBudget P E H B := by
  let decoded := DirectNaturalView.decode frame.next
  let fuel := decoded.1
  let queries := tableQueries fuel fuel
  let visits := tableQueries H H
  let Q := queryCells E B
  let limit := P+3*(visits*Q)
  let W := queryWork limit E B
  have size : fuel = logical.heap.length := by
    dsimp only [fuel,decoded]
    rw [DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,represented.next,dense]
  have capacity : fuel ≤ H := by
    have r := bounded.1
    unfold State.records at r
    omega
  have visitsBound : queries ≤ visits := by
    unfold queries visits tableQueries
    gcongr
  have weight := Nat.mul_le_mul_right Q visitsBound
  have width : frame.registers.All (fun addr => addr.length ≤ B) := by
    rw [represented.registers]
    exact bounded.2.2.2.1
  have a : value frame.registers.a = (eraseState logical).registers.a :=
    congrArg (fun words : Registers Bits => value words.a) represented.registers
  have b : value frame.registers.b = (eraseState logical).registers.b :=
    congrArg (fun words : Registers Bits => value words.b) represented.registers
  have d : value frame.registers.d = (eraseState logical).registers.d :=
    congrArg (fun words : Registers Bits => value words.d) represented.registers
  have firstCap : frame.physical.records+queries*Q ≤ limit := by unfold limit; omega
  obtain ⟨left,readLeft,_,_,readyMiddle,leftSize,leftPaid⟩ :=
    table_metered hc frame.base fuel size.ge fuel ((row_count hc).trans_le size.ge)
      frame.physical frame.registers.a a represented.store bounded.2.2.1 extent.base width.1 firstCap
  change left.state.records ≤ frame.physical.records+queries*Q at leftSize
  have secondCap : left.state.records+queries*Q ≤ limit := by unfold limit; omega
  obtain ⟨mid,readMid,_,_,readyLast,midSize,midPaid⟩ :=
    table_metered hm frame.base fuel size.ge fuel ((row_count hm).trans_le size.ge)
      left.state frame.registers.b b readyMiddle bounded.2.2.1 extent.base width.2.1 secondCap
  change mid.state.records ≤ left.state.records+queries*Q at midSize
  have finalCap : mid.state.records+queries*Q ≤ limit := by unfold limit; omega
  obtain ⟨last,readLast,_,_,_,_,lastPaid⟩ :=
    table_metered hd frame.base fuel size.ge fuel ((row_count hd).trans_le size.ge)
      mid.state frame.registers.d d readyLast bounded.2.2.1 extent.base width.2.2.2 finalCap
  have decodeWidth : frame.next.length ≤ B := by rw [represented.next]; exact bounded.2.1
  have decodedPaid : decoded.2 ≤ 16*(B+1)^2 := by
    unfold decoded
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid frame.next).trans (by gcongr)
  have memberWork := Nat.mul_le_mul_right W visitsBound
  change left.operations ≤ queries*W at leftPaid
  change mid.operations ≤ queries*W at midPaid
  change last.operations ≤ queries*W at lastPaid
  refine ⟨⟨(left.data,mid.data,last.data,last.state.source),last.state,
    decoded.2+left.operations+mid.operations+last.operations+16⟩,?_,?_⟩
  · have fold : DirectNaturalView.decode frame.next = decoded := rfl
    change table frame.base fuel fuel frame.physical frame.registers.a = some left at readLeft
    simp only [collect,fold,← show fuel = decoded.1 from rfl,readLeft,readMid,readLast,Option.bind_some,Option.map_some]
  · change decoded.2+left.operations+mid.operations+last.operations+16 ≤ 16*(B+1)^2+3*(visits*W)+16
    omega

private def postFramingBudget (sourceLength : ℕ) : ℕ :=
  let steps := AddressedRawSourceFraming.framingFuel sourceLength
  collectionBudget (AddressedRawSourceFraming.recordBound sourceLength)
    (AddressedRawSourceFraming.extentBound sourceLength) (1+steps) steps

def tablesBudget (sourceLength : ℕ) : ℕ :=
  AddressedRawSourceFraming.workBound sourceLength+postFramingBudget sourceLength+8

private theorem collection_bound (framed : Option (Machine 64) × ℕ) (parse scan : ℕ)
    (paid : framed.2 ≤ parse)
    (result : ∀ m, framed.1 = some m → ∃ got, collect m = some got ∧ got.operations ≤ scan) :
    (collectFrames framed).2 ≤ parse+scan+8 := by
  cases ok : framed.1 with
  | none =>
    simp only [collectFrames,ok,Option.bind_none,Option.map_none,Option.getD_none,Nat.add_zero]
    exact Nat.add_le_add_right (paid.trans (Nat.le_add_right parse scan)) 8
  | some m =>
    obtain ⟨got,ran,metered⟩ := result m ok
    simp only [collectFrames,ok,Option.bind_some,ran,Option.map_some,Option.getD_some]
    exact Nat.add_le_add_right (Nat.add_le_add paid metered) 8

set_option maxHeartbeats 850000 in
private theorem reached_tables (source : Bits) (m : Machine 64)
    (accepted : (AddressedRawSourceFraming.read source).1 = some m) :
    ∃ got, collect m = some got ∧ got.operations ≤ postFramingBudget source.length := by
  cases reference : EncodedVertexInput.readTables source with
  | none =>
    have invalid : ¬ ∃ costs matrix demands suffix, source = PackingSourceInput.encode costs matrix demands++suffix := by
      rintro ⟨costs,matrix,demands,suffix,wire⟩
      simp only [wire,EncodedVertexInput.readTables_prefix,Option.some_ne_none] at reference
    have rejected := (AddressedRawSourceFraming.read_none source).2 invalid
    rw [rejected] at accepted
    cases accepted
  | some data =>
    obtain ⟨costs,matrix,demands,suffix⟩ := data
    have trace := ChargedSourceTables.tables_wire ((ChargedSourceTables.tables_value source).trans reference)
    obtain ⟨state,logical,framed,represented,_,c,matrixRep,d,_,_,dense,ready,space,extent⟩ :=
      AddressedRawSourceFraming.read_checked trace
    have identity := Option.some.inj (framed.symm.trans accepted)
    subst m
    exact collect_paid state logical represented dense costs matrix demands c matrixRep d ready space extent

theorem tables_paid (source : Bits) : (tables source).2 ≤ tablesBudget source.length :=
  collection_bound (AddressedRawSourceFraming.read source) (AddressedRawSourceFraming.workBound source.length)
    (postFramingBudget source.length) (AddressedRawSourceFraming.read_paid source) (reached_tables source)

def validationBudget (sourceLength : ℕ) : ℕ :=
  tablesBudget sourceLength+ChargedSourceAssembly.parseBudget sourceLength+8

private theorem assemble_paid {α : Type} (build : EncodedVertexInput.Table → EncodedVertexInput.Table →
    EncodedVertexInput.Table → PhysicalCoverAccess.Read α) (source : Bits)
    (legacy : (PhysicalCoverAccess.Read.bind (ChargedSourceTables.tables source) (accepted build)).2+5 ≤
      ChargedSourceAssembly.parseBudget source.length) :
    (assemble build source).2 ≤ validationBudget source.length := by
  have bound := tables_paid source
  have same := (tables_value source).trans (ChargedSourceTables.tables_value source).symm
  cases parsed : ((tables source).1.map Scan.data) with
  | none =>
    simp only [assemble,parsed,Option.map_none,Option.getD_none,Nat.add_zero]
    exact Nat.add_le_add_right (bound.trans (Nat.le_add_right _ _)) 8
  | some data =>
    have sourceData : (ChargedSourceTables.tables source).1 = some data := same.symm.trans parsed
    simp only [PhysicalCoverAccess.Read.bind,sourceData] at legacy
    have assembled : (accepted build data).2 ≤ ChargedSourceAssembly.parseBudget source.length :=
      (Nat.le_add_left _ _).trans ((Nat.le_add_right _ 5).trans legacy)
    simp only [assemble,parsed,Option.map_some,Option.getD_some]
    exact Nat.add_le_add_right (Nat.add_le_add bound assembled) 8

theorem vertex_paid (source : Bits) : (vertex source).2 ≤ validationBudget source.length :=
  assemble_paid _ source (ChargedSourceAssembly.vertex_paid source)

theorem edge_paid (source : Bits) : (edge source).2 ≤ validationBudget source.length :=
  assemble_paid _ source (ChargedSourceAssembly.edge_paid source)

end DirectedFlowCutGap.AddressedCachedSourceInput
