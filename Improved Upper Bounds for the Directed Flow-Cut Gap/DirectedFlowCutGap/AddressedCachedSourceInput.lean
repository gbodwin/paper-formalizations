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

def tables (source : Bits) : Option (Scan Tables) × ℕ :=
  let framed := AddressedRawSourceFraming.read source
  let got := framed.1.bind collect
  (got,framed.2+(got.map Scan.operations).getD 0+8)

theorem tables_value (source : Bits) :
    (tables source).1.map Scan.data = EncodedVertexInput.readTables source := by
  cases reference : EncodedVertexInput.readTables source with
  | none =>
    have invalid : ¬ ∃ costs matrix demands suffix, source = PackingSourceInput.encode costs matrix demands++suffix := by
      rintro ⟨costs,matrix,demands,suffix,wire⟩
      simp only [wire,EncodedVertexInput.readTables_prefix,Option.some_ne_none] at reference
    have rejected := (AddressedRawSourceFraming.read_none source).2 invalid
    simp only [tables,rejected,Option.bind_none,Option.map_none]
  | some parsed =>
    obtain ⟨costs,matrix,demands,suffix⟩ := parsed
    have trace := ChargedSourceTables.tables_wire ((ChargedSourceTables.tables_value source).trans reference)
    obtain ⟨frame,logical,parsed,represented,rest,c,m,d,_,_,dense⟩ := AddressedRawSourceFraming.read_correct trace
    obtain ⟨got,ran,tuple,_,_⟩ := collect_spec frame logical represented dense costs matrix demands c m d
    simp only [tables,parsed,Option.bind_some,ran,Option.map_some,tuple,rest]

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

end DirectedFlowCutGap.AddressedCachedSourceInput
