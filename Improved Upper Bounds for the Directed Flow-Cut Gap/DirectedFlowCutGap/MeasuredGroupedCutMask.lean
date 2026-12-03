import DirectedFlowCutGap.DirectDemandWire
import DirectedFlowCutGap.BinaryPayloadTrie
import DirectedFlowCutGap.BinaryNaturalOperations

/-! Materialize a chosen cut as addressed flag cells. The bit ledger covers
row-major address construction and the retained trie reads and writes. -/
namespace DirectedFlowCutGap.MeasuredGroupedCutMask

open scoped BigOperators
open BinaryArithmetic (Bits value value_lt addCanonical mulCanonical canonical_values canonical_charges)
open BinaryNaturalView (encode encode_bits encode_value encode_paid)
open BinaryPayloadTrie (Store read write)
open RetainedGridState (PairFlags)

private def address {n : Nat} (dimension : Bits) (e : Fin n × Fin n) : Bits × Nat :=
  let row := encode e.1.val
  let column := encode e.2.val
  let base := mulCanonical dimension row.1
  let full := addCanonical column.1 base.1
  (full.1,row.2+column.2+base.2+full.2+4)

private theorem address_value {n : Nat} {dimension : Bits} (same : value dimension = n)
    (e : Fin n × Fin n) : value (address dimension e).1 = (finProdFinEquiv e).val := by
  simp only [address,canonical_values,encode_value,same,finProdFinEquiv_apply_val]

private theorem address_size {n : Nat} {dimension : Bits} (same : value dimension = n)
    (e : Fin n × Fin n) : (address dimension e).1.length ≤ n*n := by
  simp only [address,canonical_values,encode_value,same]
  change (finProdFinEquiv e).val.size ≤ n*n
  exact (Nat.size_le_size (finProdFinEquiv e).isLt.le).trans (BinaryNaturalOperations.size_le_self _)

private def addressBudget (n : Nat) : Nat := 544*(n+1)^2+32*(2*n+2)+4

private theorem address_paid {n : Nat} {dimension : Bits} (fit : dimension.length ≤ n)
    (e : Fin n × Fin n) : (address dimension e).2 ≤ addressBudget n := by
  let a := encode e.1.val
  let b := encode e.2.val
  let base := mulCanonical dimension a.1
  have aSize := (Nat.size_le_size e.1.isLt.le).trans (BinaryNaturalOperations.size_le_self n)
  have bSize := (Nat.size_le_size e.2.isLt.le).trans (BinaryNaturalOperations.size_le_self n)
  have aWidth : a.1.length ≤ n := by simpa only [a,encode_bits,Nat.size_eq_bits_len] using aSize
  have bWidth : b.1.length ≤ n := by simpa only [b,encode_bits,Nat.size_eq_bits_len] using bSize
  have first := (encode_paid e.1.val).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right aSize 1) 2))
  have second := (encode_paid e.2.val).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right bSize 1) 2))
  have baseWidth : base.1.length ≤ 2*n := by
    rw [(canonical_values dimension a.1).2.2.2,Nat.size_le,Nat.two_mul,Nat.pow_add]
    have left := (value_lt dimension).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two fit)
    have right := (value_lt a.1).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two aWidth)
    exact Nat.mul_lt_mul_of_lt_of_le left right.le (Nat.two_pow_pos n)
  have mul := (canonical_charges fit aWidth).2
  have plus := (canonical_charges (bWidth.trans (by omega : n ≤ 2*n)) baseWidth).1
  change a.2 ≤ _ at first
  change b.2 ≤ _ at second
  change base.2 ≤ _ at mul
  change a.2+b.2+base.2+(addCanonical b.1 base.1).2+4 ≤ _
  unfold addressBudget
  omega

private theorem canonical_key {n : Nat} {dimension : Bits} (same : value dimension = n)
    (a b : Fin n × Fin n) :
    (BinaryArithmetic.trim (address dimension a).1).1 =
        (BinaryArithmetic.trim (address dimension b).1).1 ↔ a = b := by
  obtain ⟨an,av,_,_⟩ := BinaryArithmetic.trim_spec (address dimension a).1
  obtain ⟨bn,bv,_,_⟩ := BinaryArithmetic.trim_spec (address dimension b).1
  constructor
  · intro h
    have values := congrArg value h
    rw [av,bv,address_value same,address_value same] at values
    exact finProdFinEquiv.injective (Fin.eq_of_val_eq values)
  · rintro rfl
    rfl

private def fill {n : Nat} (dimension : Bits) : List (Fin n × Fin n) → Store → Store × Nat
  | [], bank => (bank,2)
  | edge::tail, bank =>
    let index := address dimension edge
    let updated := write bank index.1 [true]
    let rest := fill dimension tail (updated.1.getD bank)
    (rest.1,index.2+updated.2+rest.2+6)

private theorem fill_value {n : Nat} {dimension : Bits} (same : value dimension = n)
    (edges : List (Fin n × Fin n)) (bank : Store) (extent : value bank.next = n*n)
    (query : Fin n × Fin n) :
    (read (fill dimension edges bank).1 (address dimension query).1).1 =
      if query ∈ edges then some [true] else (read bank (address dimension query).1).1 := by
  induction edges generalizing bank with
  | nil => simp [fill]
  | cons edge tail ih =>
    have inside : value (address dimension edge).1 < value bank.next := by
      rw [address_value same,extent]
      exact (finProdFinEquiv edge).isLt
    simp only [fill,BinaryPayloadTrie.write_value,inside,ite_true,Option.getD_some]
    rw [ih ⟨bank.next,bank.tree.insert (BinaryArithmetic.trim (address dimension edge).1).1 [true]⟩ extent]
    simp only [BinaryPayloadTrie.read_key,BinaryPayloadTrie.Tree.lookup_insert,canonical_key same,List.mem_cons]
    by_cases member : query ∈ tail <;> by_cases equal : query = edge <;> simp [member,equal]

private theorem fill_paid {n : Nat} {dimension : Bits} (same : value dimension = n)
    (fit : dimension.length ≤ n) (edges : List (Fin n × Fin n)) (bank : Store) (limit : bank.next.length ≤ n*n) :
    (fill dimension edges bank).2 ≤ edges.length*(addressBudget n+BinaryPayloadTrie.writeBudget (n*n) 1+6)+2 := by
  induction edges generalizing bank with
  | nil => simp [fill]
  | cons edge tail ih =>
    let number := address dimension edge
    let stored := write bank number.1 [true]
    have next : (stored.1.getD bank).next = bank.next := by
      simp only [stored,BinaryPayloadTrie.write_value]
      split <;> rfl
    have rest := ih (stored.1.getD bank) (next ▸ limit)
    have compute := address_paid fit edge
    have save := BinaryPayloadTrie.write_paid bank number.1 [true] limit (address_size same edge)
      (by simp : [true].length ≤ 1)
    change number.2 ≤ _ at compute
    change stored.2 ≤ _ at save
    change number.2+stored.2+(fill dimension tail (stored.1.getD bank)).2+6 ≤ _
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def cell {n : Nat} (dimension : Bits) (bank : Store) (edge : Fin n × Fin n) : Bool × Nat :=
  let index := address dimension edge
  let fetched := read bank index.1
  (fetched.1.isSome,index.2+fetched.2+4)

/-- Use the dense layout expected by the literal cut-frame writer. -/
def mask {n : Nat} (edges : List (Fin n × Fin n)) : PairFlags n × Nat :=
  let dimension := encode n
  let extent := mulCanonical dimension.1 dimension.1
  let bank := fill dimension.1 edges ⟨extent.1,.empty⟩
  let rows := Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n => cell dimension.1 bank.1 (s,t)
  (rows.map fun row => row.map Prod.fst,
    dimension.2+extent.2+bank.2+(∑ s : Fin n, ∑ t : Fin n, ((rows.get s).get t).2)+4*n*n+n+4)

theorem mask_value {n : Nat} (edges : List (Fin n × Fin n)) :
    (mask edges).1 = DirectDemandWire.mask edges.toFinset := by
  let dimension := encode n
  let extent := mulCanonical dimension.1 dimension.1
  have range : value extent.1 = n*n := by simp only [extent,canonical_values,dimension,encode_value]
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  simp only [mask,DirectDemandWire.mask,Vector.getElem_map,Vector.getElem_ofFn,cell]
  rw [fill_value (encode_value n) edges ⟨extent.1,.empty⟩ range]
  simp only [BinaryPayloadTrie.read_key,BinaryPayloadTrie.Tree.lookup_empty,List.mem_toFinset]
  by_cases present : (⟨s,hs⟩,⟨t,ht⟩) ∈ edges <;> simp [present]

def maskBudget (n : Nat) : Nat :=
  528*(n+1)^2+(n*n*(addressBudget n+BinaryPayloadTrie.writeBudget (n*n) 1+6)+2)+
    n*n*(addressBudget n+BinaryPayloadTrie.readBudget (n*n) 1+4)+4*n*n+n+4

theorem maskBudget_mono {n m : Nat} (vertices : n ≤ m) :
    maskBudget n ≤ maskBudget m := by
  unfold maskBudget addressBudget BinaryPayloadTrie.writeBudget BinaryPayloadTrie.readBudget
  gcongr

theorem mask_paid {n : Nat} (edges : List (Fin n × Fin n)) (cap : edges.length ≤ n*n) :
    (mask edges).2 ≤ maskBudget n := by
  let dimension := encode n
  let extent := mulCanonical dimension.1 dimension.1
  let start : Store := ⟨extent.1,.empty⟩
  let bank := fill dimension.1 edges start
  have number : dimension.1.length ≤ n := by
    simpa only [dimension,encode_bits,Nat.size_eq_bits_len] using BinaryNaturalOperations.size_le_self n
  have range : value start.next = n*n := by
    simp only [start,extent,canonical_values,dimension,encode_value]
  have limit : start.next.length ≤ n*n := by
    simpa only [start,extent,canonical_values,dimension,encode_value] using BinaryNaturalOperations.size_le_self (n*n)
  have inserted : bank.2 ≤ n*n*(addressBudget n+BinaryPayloadTrie.writeBudget (n*n) 1+6)+2 :=
    (fill_paid (encode_value n) number edges start limit).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _)
  have bytes (query : Fin n × Fin n) :
      (cell dimension.1 bank.1 query).2 ≤ addressBudget n+BinaryPayloadTrie.readBudget (n*n) 1+4 := by
    let index := address dimension.1 query
    have received (word : Bits) (got : (read bank.1 index.1).1 = some word) : word.length ≤ 1 := by
      change (read (fill dimension.1 edges start).1 (address dimension.1 query).1).1 = some word at got
      rw [fill_value (encode_value n) edges start range,BinaryPayloadTrie.read_key,
        show start.tree = .empty from rfl,BinaryPayloadTrie.Tree.lookup_empty] at got
      split at got
      · obtain rfl := Option.some.inj got
        simp
      · cases got
    have lookup := BinaryPayloadTrie.read_paid bank.1 index.1 (address_size (encode_value n) query) received
    exact Nat.add_le_add_right (Nat.add_le_add (address_paid number query) lookup) 4
  have readout :
      (∑ s : Fin n, ∑ t : Fin n, (cell dimension.1 bank.1 (s,t)).2) ≤
        n*n*(addressBudget n+BinaryPayloadTrie.readBudget (n*n) 1+4) := by
    calc
      _ ≤ ∑ _s : Fin n, ∑ _t : Fin n,
          (addressBudget n+BinaryPayloadTrie.readBudget (n*n) 1+4) :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ => bytes (s,t)))
      _ = _ := by simp [Nat.mul_assoc]
  have init := (encode_paid n).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (BinaryNaturalOperations.size_le_self n) 1) 2))
  have compute := (canonical_charges number number).2
  change dimension.2 ≤ _ at init
  change extent.2 ≤ _ at compute
  simp only [mask,Vector.get_ofFn]
  change dimension.2+extent.2+bank.2+
    (∑ s : Fin n, ∑ t : Fin n, (cell dimension.1 bank.1 (s,t)).2)+4*n*n+n+4 ≤ _
  unfold maskBudget
  omega

end DirectedFlowCutGap.MeasuredGroupedCutMask
