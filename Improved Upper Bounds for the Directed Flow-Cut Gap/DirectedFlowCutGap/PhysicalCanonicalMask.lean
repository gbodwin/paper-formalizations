import DirectedFlowCutGap.MeasuredGroupedCutMask
import DirectedFlowCutGap.AddressedCachedHeapReadback
import DirectedFlowCutGap.MeasuredDistinctCutSupport
import DirectedFlowCutGap.PaidMaskCount

/-! Extract the canonical signature directly from sparse physical mask
storage. Bit queries run the addressed trie emitter at flat indices. -/
namespace DirectedFlowCutGap.PhysicalCanonicalMask

open BinaryArithmetic (Bits)
open BinaryNaturalView (encode encode_bits encode_paid)
open ImmutableReferenceSimulation ImmutableReferenceTerminal
open CachedReferenceExecution (FastState)
open MeasuredGroupedCutMask (sparse sparse_read sparseBudget sparse_paid sparseCells sparse_cells)

variable {n : Nat}

private def table (edges : List (Fin n × Fin n)) : BitState 1 × Nat :=
  let mask := sparse edges
  let heap := PreparedPayloadTrie.trieInto mask.1.tree PackedWordPairTable.empty
  (⟨heap.heap,heap.next,⟨[],heap.root,[],[]⟩,[],0,[]⟩,mask.2+heap.operations+4)

def tableBudget (n count : Nat) : Nat :=
  sparseBudget n count+64*(sparseCells n count)^3+4

private theorem table_spec (edges : List (Fin n × Fin n)) :
    let ready := table edges
    ReusableAddressedHeap.Fits ready.1 ∧
      PayloadTrieReadProgram.Trie (eraseState ready.1).heap (eraseState ready.1).registers.b (sparse edges).1.tree ∧
      ready.1.heap.length ≤ sparseCells n edges.length ∧ ready.2 ≤ tableBudget n edges.length := by
  let heap := PreparedPayloadTrie.trieInto (sparse edges).1.tree PackedWordPairTable.empty
  have packed := PreparedPayloadTrie.trie_spec (sparse edges).1.tree PackedWordPairTable.empty_bound
  have bound := packed.bound
  have count : heap.heap.length ≤ sparseCells n edges.length := by
    rw [packed.length]
    simpa only [PackedWordPairTable.empty,List.length_nil,Nat.zero_add] using sparse_cells edges
  have fits : ReusableAddressedHeap.Fits (table edges).1 := by
    have emptyFits : ([] : Bits).length ≤ heap.heap.length := Nat.zero_le _
    refine ⟨bound.next_value,le_rfl,bound.next_width,bound.heap_bound,
      ⟨emptyFits,bound.root_width,emptyFits,emptyFits⟩,?_⟩
    intro frame visible
    cases visible
  refine ⟨fits,packed.representation,count,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (sparse_paid edges) (bound.charge.trans (by gcongr))) 4

private def query (store : FastState 1) (i : Fin (n*n)) : Bool × Nat :=
  let key := encode i.val
  match AddressedExecutionReadback.readRetained 1 store .r1 key.1 with
  | none => (false,key.2+4)
  | some found => (found.payload.isSome,key.2+found.operations+4)

def queryBudget (n cap : Nat) : Nat :=
  16*(n*n+1)^2+AddressedCachedHeapReadback.readBudget cap 1 (n*n)+4

private theorem query_spec (edges : List (Fin n × Fin n)) (i : Fin (n*n)) :
    let working := FastState.ofReference (table edges).1
    (query working i).1 = decide (finProdFinEquiv.symm i ∈ edges) ∧
      (query working i).2 ≤ queryBudget n (sparseCells n edges.length) := by
  let working := FastState.ofReference (table edges).1
  let key := encode i.val
  obtain ⟨fits,trie,heap,_⟩ := table_spec edges
  have width : ((BinaryPayloadTrie.read (sparse edges).1 key.1).1.getD []).length ≤ 1 := by
    change ((BinaryPayloadTrie.read (sparse edges).1 (encode i.val).1).1.getD []).length ≤ 1
    rw [sparse_read]
    split <;> decide
  obtain ⟨result,_,steps,read,payload,stepBound,_,_,_,_,_,_,_,paid⟩ :=
    AddressedExecutionReadback.readValue_spec (table edges).1 .r1 key.1 (sparse edges).1 fits trie width
  have native := AddressedExecutionReadback.readRetained_eq 1 working .r1 key.1
  rw [show working.freeze = (table edges).1 from CachedReferenceExecution.freeze_ofReference _,read] at native
  cases observed : AddressedExecutionReadback.readRetained 1 working .r1 key.1 with
  | none => simp [observed] at native
  | some data =>
    have exact : data.freeze = result := by simpa only [observed,Option.map_some,Option.some.injEq] using native
    have seen : data.payload = (BinaryPayloadTrie.read (sparse edges).1 key.1).1 :=
      (congrArg AddressedExecutionReadback.Result.payload exact).trans payload
    have charged : data.operations = result.operations := congrArg AddressedExecutionReadback.Result.operations exact
    have indexSize := (Nat.size_le_size i.isLt.le).trans (BinaryNaturalOperations.size_le_self (n*n))
    have bitsFit : key.1.length ≤ n*n := by
      simpa only [key,encode_bits,Nat.size_eq_bits_len] using indexSize
    have keyFee := (encode_paid i.val).trans (by gcongr : 16*(i.val.size+1)^2 ≤ 16*(n*n+1)^2)
    have capRead : result.operations ≤ AddressedCachedHeapReadback.readBudget (sparseCells n edges.length) 1 (n*n) := by
      apply paid.trans
      dsimp only [AddressedCachedHeapReadback.readBudget,AddressedPayloadObservation.heapLimit,completeBound,
        ImmutableReferenceSimulation.runBound,ImmutableReferenceSimulation.stepBound]
      gcongr <;> omega
    change (query working i).1 = _ ∧ (query working i).2 ≤ _
    simp only [query,show AddressedExecutionReadback.readRetained 1 working .r1 (encode i.val).1 =
      some data from observed,seen,charged]
    constructor
    · change ((BinaryPayloadTrie.read (sparse edges).1 (encode i.val).1).1).isSome = _
      rw [sparse_read]
      split <;> simp_all
    · exact Nat.add_le_add_right (Nat.add_le_add keyFee capRead) 4

def signature (cut : GroupedCutRows n) : List (Fin (n*n)) × Nat :=
  let packed := table cut.arcs
  let working := FastState.ofReference packed.1
  let cells := (List.finRange (n*n)).map fun i => (i,query working i)
  ((cells.filter fun i => i.2.1).map Prod.fst,
    packed.2+(cells.map fun i => i.2.2).sum+8*n*n+4)

theorem signature_value (cut : GroupedCutRows n) :
    (signature cut).1 = MeasuredDistinctCutSupport.key cut.edges := by
  have read (i : Fin (n*n)) :
      (query (FastState.ofReference (table cut.arcs).1) i).1 =
        decide (finProdFinEquiv.symm i ∈ cut.arcs) := (query_spec cut.arcs i).1
  unfold signature MeasuredDistinctCutSupport.key
  simp only [List.filter_map,List.map_map,Function.comp_def,read,
    GroupedCutRows.edges_toFinset,List.mem_toFinset]
  exact List.map_id _

def signatureBudget (n : Nat) : Nat :=
  tableBudget n (n*n)+n*n*queryBudget n (sparseCells n (n*n))+8*n*n+4

private theorem packed_paid (cut : GroupedCutRows n) : (table cut.arcs).2 ≤ tableBudget n (n*n) := by
  apply (table_spec cut.arcs).2.2.2.trans
  unfold tableBudget sparseCells
  have fee := MeasuredGroupedCutMask.sparseBudget_mono (le_refl n) cut.length_le
  have short := cut.length_le
  gcongr

private theorem flat_read_paid (cut : GroupedCutRows n) (i : Fin (n*n)) :
    (query (FastState.ofReference (table cut.arcs).1) i).2 ≤ queryBudget n (sparseCells n (n*n)) := by
  apply (query_spec cut.arcs i).2.trans
  have short := cut.length_le
  dsimp only [queryBudget,AddressedCachedHeapReadback.readBudget,completeBound,
    ImmutableReferenceSimulation.runBound,ImmutableReferenceSimulation.stepBound,sparseCells]
  gcongr

theorem signature_paid (cut : GroupedCutRows n) : (signature cut).2 ≤ signatureBudget n := by
  let packed := table cut.arcs
  let working := FastState.ofReference packed.1
  let cells := (List.finRange (n*n)).map fun i => (i,query working i)
  let fees := cells.map fun i => i.2.2
  have bound : packed.2 ≤ tableBudget n (n*n) := packed_paid cut
  have each (fee : Nat) (present : fee ∈ fees) : fee ≤ queryBudget n (sparseCells n (n*n)) := by
    obtain ⟨cell,found,rfl⟩ := List.mem_map.mp present
    obtain ⟨index,_,rfl⟩ := List.mem_map.mp found
    exact flat_read_paid cut index
  have feeCount : fees.length = n*n := by simp [fees,cells]
  have paid := List.sum_le_length_nsmul fees _ each
  rw [feeCount,nsmul_eq_mul] at paid
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add bound paid) _) _

def collect (cuts : List (GroupedCutRows n)) : List (List (Fin (n*n))) × Nat :=
  let rows := cuts.map signature
  (rows.map Prod.fst,(rows.map Prod.snd).sum+4*cuts.length+4)

theorem collect_value (cuts : List (GroupedCutRows n)) :
    (collect cuts).1 = (MeasuredDistinctCutSupport.collect cuts).1 := by
  rw [MeasuredDistinctCutSupport.collect_value]
  simp [collect,List.map_map,Function.comp_def,signature_value]

def collectBudget (n count : Nat) : Nat :=
  count*signatureBudget n+4*count+4

theorem collect_paid (cuts : List (GroupedCutRows n)) : (collect cuts).2 ≤ collectBudget n cuts.length := by
  let fees := (cuts.map signature).map Prod.snd
  have count : fees.length = cuts.length := by simp [fees]
  have each (fee : Nat) (hit : fee ∈ fees) : fee ≤ signatureBudget n := by
    obtain ⟨row,found,rfl⟩ := List.mem_map.mp hit
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp found
    exact signature_paid cut
  have paid := List.sum_le_length_nsmul fees _ each
  rw [count,nsmul_eq_mul] at paid
  exact Nat.add_le_add_right (Nat.add_le_add_right paid _) _

private def retain (cut : GroupedCutRows n) : FastState 1 × Nat :=
  let packed := table cut.arcs
  (FastState.ofReference packed.1,packed.2)

def prepareMasks (cuts : List (GroupedCutRows n)) : List (FastState 1) × Nat :=
  let tables := cuts.map retain
  (tables.map Prod.fst,(tables.map Prod.snd).sum+4*cuts.length+4)

def prepareMasksBudget (n groups : Nat) : Nat :=
  groups*tableBudget n (n*n)+4*groups+4

theorem prepareMasks_paid (cuts : List (GroupedCutRows n)) :
    (prepareMasks cuts).2 ≤ prepareMasksBudget n cuts.length := by
  let fees := (cuts.map retain).map Prod.snd
  have each (fee : Nat) (found : fee ∈ fees) : fee ≤ tableBudget n (n*n) := by
    obtain ⟨packed,listed,rfl⟩ := List.mem_map.mp found
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp listed
    exact packed_paid cut
  have total := List.sum_le_length_nsmul fees _ each
  have len : fees.length = cuts.length := by simp [fees]
  rw [len,nsmul_eq_mul] at total
  exact Nat.add_le_add_right (Nat.add_le_add_right total _) _

def count (tables : List (FastState 1)) (i : Fin (n*n)) : Bits × Nat :=
  let reads := tables.map fun state => query state i
  let counted := PaidMaskCount.tally (reads.map Prod.fst)
  (counted.1,counted.2+(reads.map Prod.snd).sum+4*tables.length+4)

def countBudget (n groups : Nat) : Nat :=
  PaidMaskCount.tallyBudget groups+groups*queryBudget n (sparseCells n (n*n))+4*groups+4

theorem count_spec (cuts : List (GroupedCutRows n)) (i : Fin (n*n)) :
    let result := count (prepareMasks cuts).1 i
    BinaryArithmetic.value result.1 = cuts.countP (fun cut => decide (finProdFinEquiv.symm i ∈ cut.edges)) ∧
      result.1.length ≤ cuts.length ∧ result.2 ≤ countBudget n cuts.length := by
  let tables := (prepareMasks cuts).1
  let reads := tables.map fun state => query state i
  have readback (cut : GroupedCutRows n) :
      (query (retain cut).1 i).1 = decide (finProdFinEquiv.symm i ∈ cut.edges) := by
    simpa only [retain,GroupedCutRows.edges_toFinset,List.mem_toFinset] using (query_spec cut.arcs i).1
  have flags : reads.map Prod.fst = cuts.map (fun cut => decide (finProdFinEquiv.symm i ∈ cut.edges)) := by
    simp only [reads,tables,prepareMasks,List.map_map,Function.comp_def,readback]
  have len : tables.length = cuts.length := by simp [tables,prepareMasks]
  obtain ⟨value,stored,tallied⟩ := PaidMaskCount.tally_spec (reads.map Prod.fst)
  have countFlags : (reads.map Prod.fst).length = cuts.length := by simp [reads,len]
  rw [countFlags] at stored tallied
  let fees := reads.map Prod.snd
  have each (fee : Nat) (present : fee ∈ fees) : fee ≤ queryBudget n (sparseCells n (n*n)) := by
    obtain ⟨pair,reported,rfl⟩ := List.mem_map.mp present
    obtain ⟨state,listed,rfl⟩ := List.mem_map.mp reported
    obtain ⟨kept,packed,rfl⟩ := List.mem_map.mp listed
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp packed
    exact flat_read_paid cut i
  have feeCount : fees.length = cuts.length := by simp [fees,reads,len]
  have summed := List.sum_le_length_nsmul fees _ each
  rw [feeCount,nsmul_eq_mul] at summed
  change BinaryArithmetic.value (PaidMaskCount.tally (reads.map Prod.fst)).1 = _ ∧ _ ∧
    (PaidMaskCount.tally (reads.map Prod.fst)).2+fees.sum+4*tables.length+4 ≤ _
  rw [value,flags,List.countP_map,len]
  rw [flags] at tallied
  exact ⟨rfl,stored,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add tallied summed) _) _⟩

private theorem tableBudget_mono {a b p q : Nat} (dim : a ≤ b) (count : p ≤ q) :
    tableBudget a p ≤ tableBudget b q := by
  have packed := MeasuredGroupedCutMask.sparseBudget_mono dim count
  unfold tableBudget sparseCells
  gcongr

private theorem queryBudget_mono {a b p q : Nat} (dim : a ≤ b) (count : p ≤ q) :
    queryBudget a (sparseCells a p) ≤ queryBudget b (sparseCells b q) := by
  dsimp only [queryBudget,AddressedCachedHeapReadback.readBudget,completeBound,
    ImmutableReferenceSimulation.runBound,ImmutableReferenceSimulation.stepBound,sparseCells]
  gcongr

theorem collectBudget_mono {a b p q : Nat} (dim : a ≤ b) (count : p ≤ q) :
    collectBudget a p ≤ collectBudget b q := by
  have square := Nat.mul_le_mul dim dim
  have packed := tableBudget_mono dim square
  have read := queryBudget_mono dim square
  unfold collectBudget signatureBudget
  gcongr

theorem prepareMasksBudget_mono {a b p q : Nat} (dim : a ≤ b) (count : p ≤ q) :
    prepareMasksBudget a p ≤ prepareMasksBudget b q := by
  have packed := tableBudget_mono dim (Nat.mul_le_mul dim dim)
  unfold prepareMasksBudget
  gcongr

theorem countBudget_mono {a b p q : Nat} (dim : a ≤ b) (count : p ≤ q) :
    countBudget a p ≤ countBudget b q := by
  have read := queryBudget_mono dim (Nat.mul_le_mul dim dim)
  unfold countBudget PaidMaskCount.tallyBudget
  gcongr

def distinct (cuts : List (GroupedCutRows n)) : Nat × Nat :=
  let keys := collect cuts
  let distinct := MeasuredThresholdSignatures.unique keys.1
  (distinct.1.length,keys.2+distinct.2+4*cuts.length+4)

theorem distinct_value (cuts : List (GroupedCutRows n)) :
    (distinct cuts).1 = (MeasuredDistinctCutSupport.run cuts).1 := by
  change (MeasuredThresholdSignatures.unique (collect cuts).1).1.length =
    (MeasuredThresholdSignatures.unique (MeasuredDistinctCutSupport.collect cuts).1).1.length
  rw [collect_value]

def distinctBudget (n count : Nat) : Nat :=
  collectBudget n count+MeasuredThresholdSignatures.budget (n*n) count (n*n)+4*count+4

theorem distinct_paid (cuts : List (GroupedCutRows n)) : (distinct cuts).2 ≤ distinctBudget n cuts.length := by
  have cap (ids : List (Fin (n*n))) (present : ids ∈ (collect cuts).1) : ids.length ≤ n*n := by
    rw [collect_value,MeasuredDistinctCutSupport.collect_value] at present
    obtain ⟨cut,_,rfl⟩ := List.mem_map.mp present
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have uniquePaid := MeasuredThresholdSignatures.unique_paid (collect cuts).1 cap
  have count : (collect cuts).1.length = cuts.length := by
    rw [collect_value,MeasuredDistinctCutSupport.collect_value,List.length_map,List.length_map]
  rw [count] at uniquePaid
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (collect_paid cuts) uniquePaid) _) _

end DirectedFlowCutGap.PhysicalCanonicalMask
