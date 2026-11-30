import DirectedFlowCutGap.AddressedVectorSetup

/-! Store a Boolean vector as exact one-bit payloads in the addressed trie. -/
namespace DirectedFlowCutGap.AddressedFlagVector

open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation (BitState)
open AddressedExecutionReadback (Result)

private def words {n : ℕ} (flags : Vector Bool n) : Vector Bits n := flags.map (fun bit => [bit])

def pack {n : ℕ} (flags : Vector Bool n) (source : Bits) : BitState 1 × ℕ :=
  let packed := AddressedVectorSetup.pack (0 : Fin 1) [] (words flags) source
  (packed.1,packed.2+12*n+4)

def lookup {n : ℕ} (stored : BitState 1) (i : Fin n) : Option (Result 1) :=
  AddressedVectorRead.read stored .r1 [] i

def read {n : ℕ} (stored : BitState 1) (i : Fin n) : Bool × ℕ :=
  match lookup stored i with
  | none => (false,0)
  | some result => ((result.payload.getD []).headD false,result.operations+4)

def packBudget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedVectorSetup.packBudget n (n+1) 1+12*n+4

def readBudget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedVectorRead.budget (AddressedVectorSetup.heapBudget n (n+1) 1) (n+1)+4

private theorem bit_words {n : ℕ} (flags : Vector Bool n) (i : Fin n) :
    ((words flags)[i.val]).length ≤ 1 := by
  simp only [words,Vector.getElem_map,List.length_singleton,le_rfl]

theorem pack_paid {n : ℕ} (flags : Vector Bool n) (source : Bits) :
    (pack flags source).2 ≤ packBudget n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,paid⟩ := AddressedVectorSetup.pack_spec (0 : Fin 1)
    [] (words flags) source (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) (bit_words flags)
  exact Nat.add_le_add_right (Nat.add_le_add_right paid _) 4

theorem lookup_spec {n : ℕ} (flags : Vector Bool n) (source : Bits) (i : Fin n) :
    ∃ result extra, lookup (pack flags source).1 i=some result ∧
      result.payload=some [flags[i.val]] ∧
      result.state.heap=(pack flags source).1.heap++extra ∧
      result.state.source=source ∧ result.operations+4 ≤ readBudget n := by
  let stored := AddressedVectorSetup.pack (0 : Fin 1) [] (words flags) source
  obtain ⟨trie,reference,related,layout,_,fits,held,tape,space,_⟩ := AddressedVectorSetup.pack_spec
    (0 : Fin 1) [] (words flags) source (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) (bit_words flags)
  have width : n.size ≤ n+1 := (BinaryNaturalOperations.size_le_self _).trans (Nat.le_succ _)
  obtain ⟨result,extra,reached,value,heap,_,_,_,suffix,_,_,paid⟩ := AddressedVectorRead.read_spec
    stored.1 .r1 [] (words flags) i trie reference fits held related layout (Nat.zero_le _) width
  refine ⟨result,extra,reached,by simpa only [words,Vector.getElem_map] using value,heap,suffix.trans tape,?_⟩
  apply Nat.add_le_add_right (paid.trans ?_)
  dsimp only [AddressedVectorRead.budget]
  gcongr

theorem read_value {n : ℕ} (flags : Vector Bool n) (source : Bits) (i : Fin n) :
    (read (pack flags source).1 i).1=flags[i.val] := by
  obtain ⟨_,_,reached,value,_,_,_⟩ := lookup_spec flags source i
  simp only [read,reached,value,Option.getD_some,List.headD_cons]

theorem read_paid {n : ℕ} (flags : Vector Bool n) (source : Bits) (i : Fin n) :
    (read (pack flags source).1 i).2 ≤ readBudget n := by
  obtain ⟨_,_,reached,_,_,_,paid⟩ := lookup_spec flags source i
  simpa only [read,reached] using paid

theorem packBudget_mono {m n : ℕ} (fit : m ≤ n) : packBudget m ≤ packBudget n := by
  unfold packBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget
  gcongr

theorem readBudget_mono {m n : ℕ} (fit : m ≤ n) : readBudget m ≤ readBudget n := by
  unfold readBudget AddressedVectorRead.budget AddressedVectorSetup.heapBudget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

theorem packBudget_eval (n : Polynomial ℕ) (x : ℕ) : (packBudget n).eval x=packBudget (n.eval x) := by
  simp [packBudget,AddressedVectorSetup.packBudget,AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]

theorem readBudget_eval (n : Polynomial ℕ) (x : ℕ) : (readBudget n).eval x=readBudget (n.eval x) := by
  simp [readBudget,AddressedVectorRead.budget_eval,AddressedVectorSetup.heapBudget]

end DirectedFlowCutGap.AddressedFlagVector
