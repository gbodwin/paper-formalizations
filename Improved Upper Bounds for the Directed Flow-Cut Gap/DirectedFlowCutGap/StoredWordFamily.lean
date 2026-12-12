import DirectedFlowCutGap.StoredFamilyAddressed
import DirectedFlowCutGap.PathCostMaterialization
import DirectedFlowCutGap.PackedWordPairTable

/-! Construct the list of mask words and the index in a common heap,
preserving empty words, duplicates and leading padding. -/
namespace DirectedFlowCutGap.StoredWordFamily

open BinaryArithmetic ImmutableReferenceSimulation
open BooleanTableRead (BoolList)
open PackedWordPairTable (Prepared allocate seed word Extends StateBound allocate_extends
  allocate_length allocate_bound allocate_lookup empty_bound word_spec)
open PathCostMaterialization (WordList list_extend)
open StoredFamilyProgram (Spine)

def pack : List Bits → Prepared
  | [] => seed
  | x::xs =>
    let tail := pack xs
    let item := word x tail
    allocate (.pair item.root tail.root) item

theorem preserve {h k : Heap} {p : ℕ} {xs : List Bits}
    (ext : Extends h k) (table : WordList (eraseHeap h) p xs) :
    WordList (eraseHeap k) p xs := by
  obtain ⟨extra,rfl⟩ := ext
  rw [PackedBooleanConstructor.eraseHeap_append]
  exact list_extend table _

theorem pack_spec (xs : List Bits) :
    StateBound (pack xs) ∧ WordList (eraseHeap (pack xs).heap) (value (pack xs).root) xs ∧
    (pack xs).heap.length = 1+2*xs.length+2*(xs.map List.length).sum := by
  induction xs with
  | nil =>
    exact ⟨allocate_bound empty_bound (by trivial), .nil (allocate_lookup empty_bound .nil), rfl⟩
  | cons x xs ih =>
    obtain ⟨bounded,table,length⟩ := ih
    let tail := pack xs
    let item := word x tail
    let cell := Cell.pair item.root tail.root
    have data := word_spec x bounded
    have ext := allocate_extends cell item
    have fits : cell.Bounded item.heap.length :=
      ⟨data.bound.root_width,bounded.root_width.trans data.extension.length_le⟩
    refine ⟨allocate_bound data.bound fits,.cons (allocate_lookup data.bound cell)
      (ext.word data.representation) (preserve (data.extension.trans ext) table),?_⟩
    simp only [pack,allocate_length,data.length,length,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem references {h : NaturalHeap} {p : ℕ} {xs : List Bits} (table : WordList h p xs) :
    ∃ refs, Spine h p refs ∧ refs.length = xs.length ∧
      ∀ (i : ℕ) x, xs[i]? = some x → ∃ r, refs[i]? = some r ∧ BoolList h r x := by
  induction table with
  | nil empty =>
    refine ⟨[],.nil empty,rfl,?_⟩
    simp
  | @cons p head tail x xs link bits _ ih =>
    obtain ⟨refs,spine,len,atIndex⟩ := ih
    refine ⟨head::refs,.cons link spine,congrArg Nat.succ len,?_⟩
    intro i y found
    cases i with
    | zero =>
      have same : x = y := Option.some.inj found
      exact ⟨head,rfl,same ▸ bits⟩
    | succ i => exact atIndex i y found

def cells (xs : List Bits) (key : Bits) : ℕ :=
  2+2*xs.length+2*(xs.map List.length).sum+2*key.length

def prepare (xs : List Bits) (key source : Bits) : BitState 64 × ℕ :=
  let family := pack xs
  let w := word key family
  (⟨w.heap,w.next,⟨w.root,family.root,[],[]⟩,[],48,source⟩,w.operations+16)

theorem prepare_spec (xs : List Bits) (key source : Bits) :
    let s := (prepare xs key source).1
    s.Bounded (cells xs key+1) (cells xs key) ∧ s.heap.length = cells xs key ∧
    (prepare xs key source).2 ≤ 64*(cells xs key)^3+16 ∧ s.source = source ∧
    ∃ refs, StoredFamilyMachine.Loaded s key refs ∧ refs.length = xs.length ∧
      ∀ (i : ℕ) x, xs[i]? = some x → ∃ r, refs[i]? = some r ∧ BoolList (eraseState s).heap r x := by
  obtain ⟨bounded,table,length⟩ := pack_spec xs
  have data := word_spec key bounded
  have size : (word key (pack xs)).heap.length = cells xs key := by
    rw [data.length,length,cells]
    omega
  obtain ⟨refs,spine,len,atIndex⟩ := references (preserve data.extension table)
  refine ⟨?_,size,?_,rfl,refs,⟨rfl,rfl,data.bound.next_value,data.representation,spine⟩,len,atIndex⟩
  · rw [← size]
    exact ⟨le_rfl,data.bound.next_width,data.bound.heap_bound,⟨data.bound.root_width,
      bounded.root_width.trans data.extension.length_le,Nat.zero_le _,Nat.zero_le _⟩,
      fun _ bad => by cases bad⟩
  · rw [← size]
    exact Nat.add_le_add_right data.bound.charge 16

end DirectedFlowCutGap.StoredWordFamily
