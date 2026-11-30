import DirectedFlowCutGap.PayloadTrieCommandProgram
import DirectedFlowCutGap.CachedWordPairTable

/-! Construct the literal linked argument records. All heap allocation uses
the existing charged binary append, word copy and cursor increment. -/
namespace DirectedFlowCutGap.PreparedPayloadTrieCommands

open BinaryArithmetic ImmutableReferenceSimulation BooleanTableRead
open PayloadTrieCommands (Command)
open PayloadTrieReadProgram (Entry)
open PayloadTrieCommandProgram (Arguments Schedule)
open PackedWordPairTable (Prepared StateBound Extends allocate word)

private def writing : Command → Bool
  | .copy .. => false
  | .write .. => true

private def operandWidth : Command → ℕ
  | .copy source _ => source.length
  | .write _ payload => payload.length

private def operand (command : Command) (s : Prepared) : Prepared × ℕ :=
  match command with
  | .copy source _ =>
    let key := trim source
    (word key.1 s,key.2+4)
  | .write _ payload =>
    let data := word payload s
    (allocate (.pair data.root data.root) data,4)

private def HasOperand (heap : NaturalHeap) (root : ℕ) : Command → Prop
  | .copy source _ => BoolList heap root (trim source).1
  | .write _ payload => Entry heap root (some payload)

private theorem operand_extend {h k : Heap} (ext : Extends h k) {root : ℕ} {c : Command}
    (before : HasOperand (eraseHeap h) root c) : HasOperand (eraseHeap k) root c := by
  cases c with
  | copy =>
    exact ext.word before
  | write =>
    cases before with
    | word pair data => exact .word (ext.lookup pair) (ext.word data)

private theorem operand_spec (c : Command) {s : Prepared} (valid : StateBound s) :
    let p := operand c s
    StateBound p.1 ∧ Extends s.heap p.1.heap ∧
    p.1.heap.length ≤ s.heap.length+2*operandWidth c+2 ∧
    HasOperand (eraseHeap p.1.heap) (value p.1.root) c ∧ p.2 ≤ 8*operandWidth c+5 := by
  cases c with
  | copy source address =>
    have stored := PackedWordPairTable.word_spec (trim source).1 valid
    have trimmed := trim_spec source
    refine ⟨stored.bound,stored.extension,?_,stored.representation,?_⟩
    · change (word (trim source).1 s).heap.length ≤ s.heap.length+2*source.length+2
      rw [stored.length]
      omega
    · change (trim source).2+4 ≤ 8*source.length+5
      omega
  | write address payload =>
    let stored := word payload s
    let cell : Cell Bits := .pair stored.root stored.root
    have info := PackedWordPairTable.word_spec payload valid
    have bounds : cell.Bounded stored.heap.length := ⟨info.bound.root_width,info.bound.root_width⟩
    have ext := PackedWordPairTable.allocate_extends cell stored
    refine ⟨PackedWordPairTable.allocate_bound info.bound bounds,info.extension.trans ext,?_,
      .word (PackedWordPairTable.allocate_lookup info.bound cell) (ext.word info.representation),by simp [operand,operandWidth]⟩
    change (allocate cell stored).heap.length ≤ s.heap.length+2*payload.length+2
    rw [PackedWordPairTable.allocate_length,info.length]
    omega

def prepend (c : Command) (s : Prepared) : Prepared × ℕ :=
  let source := operand c s
  let key := trim c.destination
  let dest := word key.1 source.1
  let tag := allocate (.flag (writing c)) dest
  let args := allocate (.pair source.1.root dest.root) tag
  let desc := allocate (.pair tag.root args.root) args
  (allocate (.pair desc.root s.root) desc,source.2+key.2+12)

def sizeOfCommand (c : Command) : ℕ := operandWidth c+c.destination.length+1

def scriptSize (commands : List Command) : ℕ := (commands.map sizeOfCommand).sum

private theorem prepend_spec {s : Prepared} {commands : List Command} (valid : StateBound s)
    (tail : Schedule (eraseHeap s.heap) (value s.root) commands) (c : Command) :
    let p := prepend c s
    StateBound p.1 ∧ Extends s.heap p.1.heap ∧
    p.1.heap.length ≤ s.heap.length+7*sizeOfCommand c ∧
    Schedule (eraseHeap p.1.heap) (value p.1.root) (c::commands) ∧ p.2 ≤ 18*sizeOfCommand c := by
  let src := operand c s
  let dst := word (trim c.destination).1 src.1
  let tag := allocate (.flag (writing c)) dst
  let argCell : Cell Bits := .pair src.1.root dst.root
  let args := allocate argCell tag
  let descCell : Cell Bits := .pair tag.root args.root
  let desc := allocate descCell args
  let headCell : Cell Bits := .pair desc.root s.root
  let head := allocate headCell desc
  obtain ⟨srcBound,srcExt,srcSize,srcRep,srcFee⟩ := operand_spec c valid
  have d := PackedWordPairTable.word_spec (trim c.destination).1 srcBound
  have tagBound := PackedWordPairTable.allocate_bound d.bound (c:=.flag (writing c)) trivial
  have tExt := PackedWordPairTable.allocate_extends (.flag (writing c)) dst
  have srcTag := d.extension.trans tExt
  have argBound := PackedWordPairTable.allocate_bound tagBound (c:=argCell)
    ⟨srcBound.root_width.trans srcTag.length_le,d.bound.root_width.trans tExt.length_le⟩
  have argExt := PackedWordPairTable.allocate_extends argCell tag
  have descBound := PackedWordPairTable.allocate_bound argBound (c:=descCell)
    ⟨tagBound.root_width.trans argExt.length_le,argBound.root_width⟩
  have descExt := PackedWordPairTable.allocate_extends descCell args
  have all := srcExt.trans (srcTag.trans (argExt.trans descExt))
  have headBound := PackedWordPairTable.allocate_bound descBound (c:=headCell)
    ⟨descBound.root_width,valid.root_width.trans all.length_le⟩
  have headExt := PackedWordPairTable.allocate_extends headCell desc
  have argHead := descExt.trans headExt
  have tagHead := argExt.trans argHead
  have flags := tagHead.lookup (PackedWordPairTable.allocate_lookup d.bound (.flag (writing c)))
  have argument := operand_extend (srcTag.trans tagHead) srcRep
  have address := (tExt.trans tagHead).word d.representation
  have width := (trim_spec c.destination).2.2.1
  have keyFee := (trim_spec c.destination).2.2.2
  refine ⟨headBound,all.trans headExt,?_,?_,?_⟩
  · change head.heap.length ≤ s.heap.length+7*(operandWidth c+c.destination.length+1)
    have a : tag.heap.length = dst.heap.length+1 := PackedWordPairTable.allocate_length ..
    have b : args.heap.length = tag.heap.length+1 := PackedWordPairTable.allocate_length ..
    have e : desc.heap.length = args.heap.length+1 := PackedWordPairTable.allocate_length ..
    have f : head.heap.length = desc.heap.length+1 := PackedWordPairTable.allocate_length ..
    have dataSize : dst.heap.length = src.1.heap.length+1+2*(trim c.destination).1.length := d.length
    change src.1.heap.length ≤ s.heap.length+2*operandWidth c+2 at srcSize
    omega
  · change Schedule (eraseHeap head.heap) (value head.root) (c::commands)
    apply Schedule.cons (PackedWordPairTable.allocate_lookup descBound headCell)
      (headExt.lookup (PackedWordPairTable.allocate_lookup argBound descCell))
      (argHead.lookup (PackedWordPairTable.allocate_lookup tagBound argCell))
    · cases c with
      | copy => exact .copy flags argument address
      | write => exact .write flags argument address
    · obtain ⟨extra,shape⟩ := all.trans headExt
      rw [shape,PackedBooleanConstructor.eraseHeap_append]
      exact tail.extend (eraseHeap extra)
  · change src.2+(trim c.destination).2+12 ≤ 18*(operandWidth c+c.destination.length+1)
    change src.2 ≤ 8*operandWidth c+5 at srcFee
    omega

def into : List Command → Prepared → Prepared × ℕ
  | [],s => (allocate .nil s,1)
  | c::rest,s =>
    let tail := into rest s
    let next := prepend c tail.1
    (next.1,tail.2+next.2)

private def freezeCommand (r : CachedWordPairTable.Prepared × ℕ) : Prepared × ℕ :=
  (CachedWordPairTable.freeze r.1,r.2)

private def operandCached (c : Command) (s : CachedWordPairTable.Prepared) :
    CachedWordPairTable.Prepared × ℕ :=
  match c with
  | .copy source _ =>
    let key := trim source
    (CachedWordPairTable.word key.1 s,key.2+4)
  | .write _ payload =>
    let data := CachedWordPairTable.word payload s
    (CachedWordPairTable.allocate (.pair data.root data.root) data,4)

private theorem operandCached_eq (c : Command) (s : CachedWordPairTable.Prepared) :
    freezeCommand (operandCached c s)=operand c (CachedWordPairTable.freeze s) := by
  cases c with
  | copy source destination =>
    simp only [freezeCommand,operandCached,operand,CachedWordPairTable.freeze_word]
  | write destination payload =>
    let word := CachedWordPairTable.word payload s
    have same := CachedWordPairTable.freeze_word payload s
    have rootSame : word.root=(PackedWordPairTable.word payload (CachedWordPairTable.freeze s)).root :=
      congrArg PackedWordPairTable.Prepared.root same
    change (CachedWordPairTable.freeze (CachedWordPairTable.allocate (.pair word.root word.root) word),4)=_
    rw [CachedWordPairTable.freeze_allocate,rootSame,same]
    rfl

private def prependCached (c : Command) (s : CachedWordPairTable.Prepared) : CachedWordPairTable.Prepared × ℕ :=
  let source := operandCached c s
  let key := trim c.destination
  let dest := CachedWordPairTable.word key.1 source.1
  let tag := CachedWordPairTable.allocate (.flag (writing c)) dest
  let args := CachedWordPairTable.allocate (.pair source.1.root dest.root) tag
  let desc := CachedWordPairTable.allocate (.pair tag.root args.root) args
  (CachedWordPairTable.allocate (.pair desc.root s.root) desc,source.2+key.2+12)

private theorem prependCached_eq (c : Command) (s : CachedWordPairTable.Prepared) :
    freezeCommand (prependCached c s)=prepend c (CachedWordPairTable.freeze s) := by
  let source := operandCached c s
  let expected := operand c (CachedWordPairTable.freeze s)
  let key := trim c.destination
  let dest := CachedWordPairTable.word key.1 source.1
  let tag := CachedWordPairTable.allocate (.flag (writing c)) dest
  let args := CachedWordPairTable.allocate (.pair source.1.root dest.root) tag
  let desc := CachedWordPairTable.allocate (.pair tag.root args.root) args
  have src : CachedWordPairTable.freeze source.1=expected.1 := congrArg Prod.fst (operandCached_eq c s)
  have sourcePaid : source.2=expected.2 := congrArg Prod.snd (operandCached_eq c s)
  have srcRoot : source.1.root=expected.1.root := congrArg Prepared.root src
  have dst : CachedWordPairTable.freeze dest=word key.1 expected.1 := by
    unfold dest
    rw [CachedWordPairTable.freeze_word,src]
  have dstRoot : dest.root=(word key.1 expected.1).root := congrArg Prepared.root dst
  let op := allocate (.flag (writing c)) (word key.1 expected.1)
  have tagSame : CachedWordPairTable.freeze tag=op := by
    unfold tag op
    rw [CachedWordPairTable.freeze_allocate,dst]
  have tagRoot : tag.root=op.root := congrArg Prepared.root tagSame
  let parameters := allocate (.pair expected.1.root (word key.1 expected.1).root) op
  have argsSame : CachedWordPairTable.freeze args=parameters := by
    unfold args parameters
    rw [CachedWordPairTable.freeze_allocate,srcRoot,dstRoot,tagSame]
  have argsRoot : args.root=parameters.root := congrArg Prepared.root argsSame
  let instruction := allocate (.pair op.root parameters.root) parameters
  have descSame : CachedWordPairTable.freeze desc=instruction := by
    unfold desc instruction
    rw [CachedWordPairTable.freeze_allocate,tagRoot,argsRoot,argsSame]
  have descRoot : desc.root=instruction.root := congrArg Prepared.root descSame
  change (CachedWordPairTable.freeze (CachedWordPairTable.allocate (.pair desc.root s.root) desc),
    source.2+key.2+12)=_
  rw [CachedWordPairTable.freeze_allocate,descRoot,descSame,sourcePaid]
  rfl

/-- Build the literal argument table without rebuilding the prefix cache between words. -/
def intoCached : List Command → CachedWordPairTable.Prepared → CachedWordPairTable.Prepared × ℕ
  | [],s => (CachedWordPairTable.allocate .nil s,1)
  | c::rest,s =>
    let tail := intoCached rest s
    let next := prependCached c tail.1
    (next.1,tail.2+next.2)

theorem intoCached_eq (commands : List Command) (s : CachedWordPairTable.Prepared) :
    (CachedWordPairTable.freeze (intoCached commands s).1,(intoCached commands s).2)=
      into commands (CachedWordPairTable.freeze s) := by
  induction commands with
  | nil => simp only [intoCached,into,CachedWordPairTable.freeze_allocate]
  | cons c rest ih =>
    let tail := intoCached rest s
    let head := prependCached c tail.1
    have tailState : CachedWordPairTable.freeze tail.1=(into rest (CachedWordPairTable.freeze s)).1 :=
      congrArg Prod.fst ih
    have tailPaid : tail.2=(into rest (CachedWordPairTable.freeze s)).2 := congrArg Prod.snd ih
    have headEq := prependCached_eq c tail.1
    rw [tailState] at headEq
    have headPaid : (freezeCommand (prependCached c tail.1)).2=
        (prepend c (into rest (CachedWordPairTable.freeze s)).1).2 := congrArg Prod.snd headEq
    have headState : (freezeCommand (prependCached c tail.1)).1=
        (prepend c (into rest (CachedWordPairTable.freeze s)).1).1 := congrArg Prod.fst headEq
    change head.2=_ at headPaid
    change CachedWordPairTable.freeze head.1=_ at headState
    change (CachedWordPairTable.freeze head.1,tail.2+head.2)=_
    rw [tailPaid,headState,headPaid]
    rfl

theorem into_spec (commands : List Command) {s : Prepared} (valid : StateBound s) :
    let p := into commands s
    StateBound p.1 ∧ Extends s.heap p.1.heap ∧
    p.1.heap.length ≤ s.heap.length+7*scriptSize commands+1 ∧
    Schedule (eraseHeap p.1.heap) (value p.1.root) commands ∧ p.2 ≤ 18*scriptSize commands+1 := by
  induction commands with
  | nil =>
    exact ⟨PackedWordPairTable.allocate_bound valid trivial,PackedWordPairTable.allocate_extends ..,
      by simp [into,scriptSize],.nil (PackedWordPairTable.allocate_lookup valid .nil),by simp [into,scriptSize]⟩
  | cons command rest ih =>
    obtain ⟨bounded,extended,space,stored,paid⟩ := ih
    obtain ⟨next,more,moreSpace,literal,morePaid⟩ := prepend_spec bounded stored command
    refine ⟨next,extended.trans more,?_,literal,?_⟩
    · simp only [into,scriptSize,List.map_cons,List.sum_cons] at space ⊢
      omega
    · simp only [into,scriptSize,List.map_cons,List.sum_cons] at paid ⊢
      omega

end DirectedFlowCutGap.PreparedPayloadTrieCommands
