import DirectedFlowCutGap.AddressedVectorSetup
import DirectedFlowCutGap.RetainedGridState

/-! Pack a square Boolean table once and read actual one-bit payloads at
row-major binary addresses. A query can keep the original packed state. -/
namespace DirectedFlowCutGap.AddressedClosedBooleanMatrix

open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation (BitState)
open RetainedGridState (PairFlags)
open AddressedExecutionReadback (Result)

private def words {m : ℕ} (table : PairFlags m) : Vector Bits (m*m) :=
  Vector.ofFn fun i =>
    let (s,t) := finProdFinEquiv.symm i
    [table[s.val][t.val]]

private theorem words_at {m : ℕ} (table : PairFlags m) (s t : Fin m) :
    (words table)[(finProdFinEquiv (s,t)).val]=[table[s.val][t.val]] := by
  simp only [words,Vector.getElem_ofFn]
  let p : Fin m × Fin m := (s,t)
  let q := finProdFinEquiv.symm (finProdFinEquiv p)
  change [table[q.1.val][q.2.val]] = _
  exact congrArg (fun v : Fin m × Fin m => [table[v.1.val][v.2.val]])
    (finProdFinEquiv.symm_apply_apply p)

def pack {m : ℕ} (table : PairFlags m) (source : Bits) : BitState 1 × ℕ :=
  let packed := AddressedVectorSetup.pack (0 : Fin 1) [] (words table) source
  (packed.1,packed.2+12*(m*m)+4)

def lookup {m : ℕ} (stored : BitState 1) (s t : Fin m) : Option (Result 1) :=
  AddressedVectorRead.read stored .r1 [] (finProdFinEquiv (s,t))

def read {m : ℕ} (stored : BitState 1) (s t : Fin m) : Bool × ℕ :=
  match lookup stored s t with
  | none => (false,0)
  | some result => ((result.payload.getD []).headD false,result.operations+4)

def packBudget {R : Type*} [Semiring R] (m : R) : R :=
  AddressedVectorSetup.packBudget (m*m) (m*m+1) 1+12*(m*m)+4

def readBudget {R : Type*} [Semiring R] (m : R) : R :=
  AddressedVectorRead.budget (AddressedVectorSetup.heapBudget (m*m) (m*m+1) 1) (m*m+1)+4

private theorem bit_words {m : ℕ} (table : PairFlags m) (i : Fin (m*m)) :
    ((words table)[i.val]).length ≤ 1 := by
  simp only [words,Vector.getElem_ofFn,List.length_singleton,le_rfl]

theorem pack_paid {m : ℕ} (table : PairFlags m) (source : Bits) :
    (pack table source).2 ≤ packBudget m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,paid⟩ := AddressedVectorSetup.pack_spec (0 : Fin 1)
    [] (words table) source (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) (bit_words table)
  exact Nat.add_le_add_right (Nat.add_le_add_right paid _) 4

theorem lookup_spec {m : ℕ} (table : PairFlags m) (source : Bits) (s t : Fin m) :
    ∃ result extra, lookup (pack table source).1 s t=some result ∧
      result.payload=some [table[s.val][t.val]] ∧
      result.state.heap=(pack table source).1.heap++extra ∧
      result.state.source=source ∧ result.operations+4 ≤ readBudget m := by
  let stored := AddressedVectorSetup.pack (0 : Fin 1) [] (words table) source
  obtain ⟨trie,reference,related,layout,_,fits,held,tape,space,_⟩ := AddressedVectorSetup.pack_spec
    (0 : Fin 1) [] (words table) source (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) (bit_words table)
  have width : (m*m).size ≤ m*m+1 := (BinaryNaturalOperations.size_le_self _).trans (Nat.le_succ _)
  obtain ⟨result,extra,reached,value,heap,_,_,_,suffix,_,_,paid⟩ := AddressedVectorRead.read_spec
    stored.1 .r1 [] (words table) (finProdFinEquiv (s,t)) trie reference fits held related layout (Nat.zero_le _) width
  refine ⟨result,extra,reached,value.trans (congrArg some (words_at table s t)),heap,suffix.trans tape,?_⟩
  apply Nat.add_le_add_right (paid.trans ?_)
  dsimp only [AddressedVectorRead.budget]
  gcongr

theorem read_value {m : ℕ} (table : PairFlags m) (source : Bits) (s t : Fin m) :
    (read (pack table source).1 s t).1=table[s.val][t.val] := by
  obtain ⟨_,_,reached,value,_,_,_⟩ := lookup_spec table source s t
  simp only [read,reached,value,Option.getD_some,List.headD_cons]

theorem read_paid {m : ℕ} (table : PairFlags m) (source : Bits) (s t : Fin m) :
    (read (pack table source).1 s t).2 ≤ readBudget m := by
  obtain ⟨_,_,reached,_,_,_,paid⟩ := lookup_spec table source s t
  simpa only [read,reached] using paid

theorem packBudget_mono {m n : ℕ} (fit : m ≤ n) : packBudget m ≤ packBudget n := by
  unfold packBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget
  gcongr

theorem readBudget_mono {m n : ℕ} (fit : m ≤ n) : readBudget m ≤ readBudget n := by
  unfold readBudget AddressedVectorRead.budget AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

theorem packBudget_eval (m : Polynomial ℕ) (x : ℕ) : (packBudget m).eval x=packBudget (m.eval x) := by
  simp [packBudget,AddressedVectorSetup.packBudget,AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]

theorem readBudget_eval (m : Polynomial ℕ) (x : ℕ) : (readBudget m).eval x=readBudget (m.eval x) := by
  simp [readBudget,AddressedVectorRead.budget_eval,AddressedVectorSetup.heapBudget]

end DirectedFlowCutGap.AddressedClosedBooleanMatrix
