import DirectedFlowCutGap.AddressedCompactRawSourceFraming
import DirectedFlowCutGap.AddressedCompactSourceTable
import DirectedFlowCutGap.ChargedSourceAssembly

/-! Compose literal compact source framing and reached table queries with
the original checked typed validators. -/
namespace DirectedFlowCutGap.AddressedCompactSourceInput

open BinaryArithmetic ImmutableReferenceSimulation Polynomial
open AddressedCachedController (Machine)
open AddressedCompactController (Represents)
open AddressedCompactResourcePolynomial (lookupWork lookupWork_eval recordLimit runLimit)
open AddressedCompactRawSourceFraming (framingFuel recordBound workBound recordBound_eval initialRecords)
open PhysicalCoverAccess (Read)
open WordPairTableRead (Table)

abbrev Tables := EncodedVertexInput.Table × EncodedVertexInput.Table × EncodedVertexInput.Table × Bits

private def gather (frame : Machine 64) (size : ℕ) : Read Tables :=
  Read.bind (AddressedCompactSourceTable.read frame size frame.registers.a) fun costs =>
  Read.bind (AddressedCompactSourceTable.read frame size frame.registers.b) fun matrix =>
  Read.bind (AddressedCompactSourceTable.read frame size frame.registers.d) fun demands =>
    (some (costs,matrix,demands,frame.physical.source),0)

def collect (frame : Machine 64) : Read Tables :=
  let size := DirectNaturalView.decode frame.next
  let tables := gather frame size.1
  (tables.1,tables.2+size.2+8)

def collectionBudget {R : Type*} [Semiring R] (H B fee : R) : R :=
  3*AddressedCompactSourceTable.budget H fee+16*(B+1)^2+8

set_option maxHeartbeats 700000 in
theorem collect_spec {H B P A : ℕ} {frame : Machine 64} {logical : BitState 64}
    (related : Represents frame logical) (bounded : logical.Bounded H B) (records : frame.physical.records ≤ P)
    (base : frame.base.length ≤ A) {costs matrix demands : EncodedVertexInput.Table}
    (c : Table (eraseState logical).heap (eraseState logical).registers.a costs)
    (m : Table (eraseState logical).heap (eraseState logical).registers.b matrix)
    (d : Table (eraseState logical).heap (eraseState logical).registers.d demands) :
    (collect frame).1=some (costs,matrix,demands,frame.physical.source) ∧
      (collect frame).2 ≤ collectionBudget H B (lookupWork P A B+4) := by
  let size := DirectNaturalView.decode frame.next
  have numeric : size.1=logical.heap.length := by
    simp only [size,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,related.next,related.dense]
  have width : frame.next.length ≤ B := by rw [related.next]; exact bounded.2.1
  have copied : size.2 ≤ 16*(B+1)^2 := by
    unfold size
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid frame.next).trans (by gcongr)
  have registers : frame.registers.All (fun a => a.length ≤ B) := related.registers.symm ▸ bounded.2.2.2.1
  have costTable : Table (eraseHeap logical.heap) (value frame.registers.a) costs := by rw [related.registers]; exact c
  have matrixTable : Table (eraseHeap logical.heap) (value frame.registers.b) matrix := by rw [related.registers]; exact m
  have demandTable : Table (eraseHeap logical.heap) (value frame.registers.d) demands := by rw [related.registers]; exact d
  let first := AddressedCompactSourceTable.read frame logical.heap.length frame.registers.a
  let second := AddressedCompactSourceTable.read frame logical.heap.length frame.registers.b
  let third := AddressedCompactSourceTable.read frame logical.heap.length frame.registers.d
  obtain ⟨costData,costFee⟩ := AddressedCompactSourceTable.read_spec related bounded records base _ registers.1 costTable
  obtain ⟨matrixData,matrixFee⟩ :=
    AddressedCompactSourceTable.read_spec related bounded records base _ registers.2.1 matrixTable
  obtain ⟨demandData,demandFee⟩ :=
    AddressedCompactSourceTable.read_spec related bounded records base _ registers.2.2.2 demandTable
  have collected : gather frame size.1=(some (costs,matrix,demands,frame.physical.source),first.2+(second.2+(third.2+0))) := by
    unfold gather
    rw [numeric]
    simp only [Read.bind,costData,matrixData,demandData,first,second,third]
  change (gather frame size.1).1=some (costs,matrix,demands,frame.physical.source) ∧
    (gather frame size.1).2+size.2+8 ≤ _
  rw [collected]
  refine ⟨rfl,?_⟩
  unfold collectionBudget
  change first.2 ≤ _ at costFee
  change second.2 ≤ _ at matrixFee
  change third.2 ≤ _ at demandFee
  omega

def tables (source : Bits) : Read Tables := Read.bind (AddressedCompactRawSourceFraming.read source) collect

def postFramingBudget (sourceLength : ℕ) : ℕ :=
  let steps := framingFuel sourceLength
  collectionBudget (1+steps) steps (lookupWork (recordBound sourceLength) 0 steps+4)

def tablesBudget (sourceLength : ℕ) : ℕ := workBound sourceLength+postFramingBudget sourceLength

set_option maxHeartbeats 900000 in
theorem tables_spec (source : Bits) :
    (tables source).1=EncodedVertexInput.readTables source ∧ (tables source).2 ≤ tablesBudget source.length := by
  have framedPaid := AddressedCompactRawSourceFraming.read_paid source
  cases reference : EncodedVertexInput.readTables source with
  | none =>
    have invalid : ¬ ∃ costs matrix demands suffix, source=PackingSourceInput.encode costs matrix demands++suffix := by
      rintro ⟨costs,matrix,demands,suffix,wire⟩
      simp only [wire,EncodedVertexInput.readTables_prefix,Option.some_ne_none] at reference
    have rejected := (AddressedCompactRawSourceFraming.read_none source).2 invalid
    simp only [tables,Read.bind,rejected]
    exact ⟨trivial,framedPaid.trans (Nat.le_add_right _ _)⟩
  | some data =>
    obtain ⟨costs,matrix,demands,suffix⟩ := data
    have wire := ChargedSourceTables.tables_wire ((ChargedSourceTables.tables_value source).trans reference)
    obtain ⟨frame,logical,ran,related,tape,c,m,d,_,_,_,bounded,space,base⟩ :=
      AddressedCompactRawSourceFraming.read_checked wire
    obtain ⟨decoded,metered⟩ := collect_spec related bounded space base c m d
    simp only [tables,Read.bind,ran,decoded,tape]
    exact ⟨trivial,Nat.add_le_add framedPaid metered⟩

private def accepted {α : Type} (build : EncodedVertexInput.Table → EncodedVertexInput.Table →
    EncodedVertexInput.Table → Read α) : Tables → Read α
  | (costs,matrix,demands,suffix) =>
      if suffix.isEmpty then build costs matrix demands else Read.failure

private def assemble {α : Type} (build : EncodedVertexInput.Table → EncodedVertexInput.Table →
    EncodedVertexInput.Table → Read α) (source : Bits) : Read α :=
  let got := Read.bind (tables source) (accepted build)
  (got.1,got.2+8)

def vertex (source : Bits) : Read EncodedVertexInput.Input := assemble ChargedSourceAssembly.vertexAssembly source

def edge (source : Bits) : Read (Σ n, EncodedEdgeInput.Input n) := assemble ChargedSourceAssembly.edgeAssembly source

theorem vertex_value (source : Bits) : (vertex source).1=EncodedVertexInput.parse source := by
  change (tables source >>= accepted ChargedSourceAssembly.vertexAssembly).1 = _
  rw [Read.bind_value,(tables_spec source).1,EncodedVertexInput.parse]
  congr 1
  funext data
  obtain ⟨costs,matrix,demands,suffix⟩ := data
  by_cases empty : suffix.isEmpty=true <;>
    simp [accepted,empty,Read.failure,ChargedSourceAssembly.vertexAssembly_value]

theorem edge_value (source : Bits) : (edge source).1=EncodedEdgeInput.parse source := by
  change (tables source >>= accepted ChargedSourceAssembly.edgeAssembly).1 = _
  rw [Read.bind_value,(tables_spec source).1,EncodedEdgeInput.parse]
  congr 1
  funext data
  obtain ⟨costs,matrix,demands,suffix⟩ := data
  by_cases empty : suffix.isEmpty=true <;>
    simp [accepted,empty,Read.failure,ChargedSourceAssembly.edgeAssembly_value]

def validationBudget (sourceLength : ℕ) : ℕ := tablesBudget sourceLength+ChargedSourceAssembly.parseBudget sourceLength+8

private theorem assemble_paid {α : Type} (build : EncodedVertexInput.Table → EncodedVertexInput.Table →
    EncodedVertexInput.Table → Read α) (source : Bits)
    (legacy : (Read.bind (ChargedSourceTables.tables source) (accepted build)).2+5 ≤
      ChargedSourceAssembly.parseBudget source.length) :
    (assemble build source).2 ≤ validationBudget source.length := by
  obtain ⟨value,paid⟩ := tables_spec source
  have same := value.trans (ChargedSourceTables.tables_value source).symm
  refine Nat.add_le_add_right (Read.bind_bound paid ?_) 8
  intro data got
  have sourceData : (ChargedSourceTables.tables source).1=some data := same.symm.trans got
  simp only [Read.bind,sourceData] at legacy
  omega

theorem vertex_paid (source : Bits) : (vertex source).2 ≤ validationBudget source.length :=
  assemble_paid _ source (ChargedSourceAssembly.vertex_paid source)

theorem edge_paid (source : Bits) : (edge source).2 ≤ validationBudget source.length :=
  assemble_paid _ source (ChargedSourceAssembly.edge_paid source)

noncomputable def validationPolynomial : Polynomial ℕ :=
  let steps := framingFuel X
  let records := recordLimit (C initialRecords) 0 0 1 0 steps
  let start := C (AddressedCompactExecution.start (0 : Fin 1) []).2
  let framer := start+runLimit 64 (C initialRecords) 0 0 1 0 steps+8*(X+6)+4*X+16
  framer+collectionBudget (1+steps) steps (lookupWork records 0 steps+4)+ChargedSourceAssembly.parsePolynomial+8

theorem validationPolynomial_eval (x : ℕ) : validationPolynomial.eval x=validationBudget x := by
  simp only [validationPolynomial,validationBudget,tablesBudget,postFramingBudget,workBound,recordBound,
   AddressedCompactResourcePolynomial.runLimit_eval,AddressedCompactResourcePolynomial.recordLimit_eval,lookupWork_eval,collectionBudget,
   AddressedCompactSourceTable.budget_eval,ChargedSourceAssembly.parsePolynomial_eval,
   framingFuel,eval_add,eval_mul,eval_pow,eval_C,eval_zero,eval_one,eval_ofNat,eval_X]

end DirectedFlowCutGap.AddressedCompactSourceInput
