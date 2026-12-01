import DirectedFlowCutGap.BinaryRowFrameCodec
import DirectedFlowCutGap.EncodedVertexSolver

/-! Save the output and the three fee counters of a reached sample as
addressed binary words. The active continuation keeps the unread tape. -/
namespace DirectedFlowCutGap.AddressedSampleFrameCodec

open EncodedVertexSolver (Output)
open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)

structure Frame (n : ℕ) where
  output : Output n
  selectedFee : ℕ
  sampleFee : ℕ
  measuredWork : ℕ

private abbrev Word (n : ℕ) := AddressedRowFrameWords.Frame n

private structure Fields (n : ℕ) where
  mask : Vector Bool n
  tag : ℕ
  source : ℕ
  target : ℕ

private def fields {n : ℕ} : Output n → Fields n
  | .invalid => ⟨Vector.replicate n false,0,0,0⟩
  | .cut mask => ⟨mask,1,0,0⟩
  | .infeasible (s,t) => ⟨Vector.replicate n false,2,s.val,t.val⟩

private def pack {n : ℕ} (frame : Frame n) : List (Word n) :=
  let data := fields frame.output
  let empty := Vector.replicate n false
  [⟨data.mask,data.tag,frame.selectedFee⟩,
   ⟨empty,frame.sampleFee,frame.measuredWork⟩,
   ⟨empty,data.source,data.target⟩]

private def restoreOutput {n : ℕ} (first endpoints : Word n) : Option (Output n) :=
  match first.paid with
  | 0 => some .invalid
  | 1 => some (.cut first.mask)
  | 2 =>
    if valid : endpoints.paid < n ∧ endpoints.fee < n then
      some (.infeasible (⟨endpoints.paid,valid.1⟩,⟨endpoints.fee,valid.2⟩))
    else none
  | _ => none

private def restore {n : ℕ} : List (Word n) → Option (List (Frame n))
  | [] => some []
  | first :: fees :: endpoints :: tail => do
    let out ← restoreOutput first endpoints
    let later ← restore tail
    pure (⟨out,first.fee,fees.paid,fees.fee⟩ :: later)
  | _ => none

private theorem restore_append {n : ℕ} (frame : Frame n) (tail : List (Word n)) :
    restore (pack frame ++ tail) = (restore tail).map (frame :: ·) := by
  obtain ⟨out,selected,total,measured⟩ := frame
  cases out with
  | invalid =>
    simp only [pack,fields,restore,List.cons_append,List.nil_append,restoreOutput]
    cases restore tail <;> rfl
  | cut mask =>
    simp only [pack,fields,restore,List.cons_append,List.nil_append,restoreOutput]
    cases restore tail <;> rfl
  | infeasible demand =>
    obtain ⟨s,t⟩ := demand
    simp only [pack,fields,restore,List.cons_append,List.nil_append,restoreOutput,
      s.isLt,t.isLt,and_self,dite_true]
    cases restore tail <;> rfl

private theorem restore_packed {n : ℕ} (frames : List (Frame n)) :
    restore (frames.flatMap pack) = some frames := by
  induction frames with
  | nil => rfl
  | cons frame later ih => simp only [List.flatMap_cons,restore_append,ih,Option.map_some]

private theorem packed_count {n : ℕ} (frames : List (Frame n)) :
    (frames.flatMap pack).length = 3*frames.length := by
  induction frames with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.flatMap_cons,List.length_append,pack,List.length_cons,List.length_nil,ih,Nat.mul_succ]
    omega

private theorem fields_fit {n : ℕ} (out : Output n) :
    (fields out).tag.size ≤ 2 ∧ (fields out).source.size ≤ n ∧ (fields out).target.size ≤ n := by
  cases out with
  | invalid => simp [fields]
  | cut _ => simp [fields, Nat.size]
  | infeasible pair =>
    obtain ⟨s,t⟩ := pair
    exact ⟨by change (2 : ℕ).size ≤ 2; decide,
      (BinaryNaturalOperations.size_le_self _).trans s.isLt.le,
      (BinaryNaturalOperations.size_le_self _).trans t.isLt.le⟩

private theorem packed_fit {n B : ℕ} (frame : Frame n)
    (fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B)
    (word : Word n) (present : word ∈ pack frame) :
    word.paid.size ≤ n+B+2 ∧ word.fee.size ≤ n+B+2 := by
  obtain ⟨tag,source,target⟩ := fields_fit frame.output
  obtain ⟨selected,total,work⟩ := fits
  simp only [pack,List.mem_cons,List.mem_nil_iff,or_false] at present
  rcases present with rfl | rfl | rfl <;> dsimp only <;> omega

private def transportFee {R : Type*} [Semiring R] (n count : R) : R := count*(12*n+24)+4

def budget {R : Type*} [Semiring R] (n count B : R) : R :=
  BinaryRowFrameCodec.runBudget n (3*count) (n+B+2)+transportFee n count

theorem budget_mono {n c B n' c' B' : ℕ} (dimension : n ≤ n') (count : c ≤ c') (width : B ≤ B') :
    budget n c B ≤ budget n' c' B' := by
  have words := BinaryRowFrameCodec.runBudget_mono dimension (Nat.mul_le_mul_left 3 count)
    (Nat.add_le_add_right (Nat.add_le_add dimension width) 2)
  have layout : transportFee n c ≤ transportFee n' c' := by
    unfold transportFee
    gcongr
  exact Nat.add_le_add words layout

theorem budget_count_mono (n B : ℕ) {c d : ℕ} (count : c ≤ d) :
    budget n c B ≤ budget n d B :=
  budget_mono le_rfl count le_rfl

open Polynomial in
theorem budget_eval (n count B : Polynomial ℕ) (x : ℕ) :
    (budget n count B).eval x = budget (n.eval x) (count.eval x) (B.eval x) := by
  simp only [budget, transportFee, BinaryRowFrameCodec.runBudget_eval, eval_add, eval_mul, eval_ofNat]

/-- Take the reached sample frames through the binary row codec and recover
the same tagged results and counters in the same order. -/
def run {n : ℕ} (frames : List (Frame n)) : Option (List (Frame n) × ℕ) := do
  let (words, work) ← BinaryRowFrameCodec.run (frames.flatMap pack)
  let decoded ← restore words
  pure (decoded,work+transportFee n frames.length)

theorem run_spec {n B : ℕ} (frames : List (Frame n))
    (fits : ∀ frame ∈ frames, frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    ∃ work ≤ budget n frames.length B, run frames = some (frames,work) := by
  have encoded (word : Word n) (present : word ∈ frames.flatMap pack) :
      word.paid.size ≤ n+B+2 ∧ word.fee.size ≤ n+B+2 := by
    obtain ⟨frame, member, data⟩ := List.mem_flatMap.mp present
    exact packed_fit frame (fits frame member) word data
  obtain ⟨work, paid, exactWords⟩ := BinaryRowFrameCodec.run_spec (frames.flatMap pack) encoded
  rw [packed_count] at paid
  refine ⟨work+transportFee n frames.length,Nat.add_le_add_right paid _,?_⟩
  change (BinaryRowFrameCodec.run (frames.flatMap pack)).bind _ = _
  rw [exactWords]
  change (restore (frames.flatMap pack)).bind _ = _
  rw [restore_packed]
  rfl

private def writeWords {n : ℕ} : List (Word n) → Bits × ℕ
  | [] => ([],4)
  | first :: rest =>
    let encoded := BinaryRowFrameCodec.write first
    let later := writeWords rest
    (encoded.1 ++ later.1,encoded.2+later.2+encoded.1.length+4)

private theorem writeWords_spec {n B : ℕ} (words : List (Word n))
    (fits : ∀ word ∈ words, word.paid.size ≤ B ∧ word.fee.size ≤ B) :
    (writeWords words).1 = words.flatMap AddressedRowFrameWords.encode ∧
      (writeWords words).1.length ≤ words.length * AddressedRowFrameWords.width n B ∧
      (writeWords words).2 ≤ words.length *
        (BinaryRowFrameCodec.budget n B+AddressedRowFrameWords.width n B+4)+4 := by
  induction words with
  | nil => simp [writeWords]
  | cons first rest ih =>
    obtain ⟨fitsPaid,fitsFee⟩ := fits first (by simp)
    obtain ⟨encoded,paid⟩ := BinaryRowFrameCodec.write_spec first fitsPaid fitsFee
    have encodedWidth : (BinaryRowFrameCodec.write first).1.length ≤ AddressedRowFrameWords.width n B := by
      rw [encoded]
      exact AddressedRowFrameWords.encode_width first fitsPaid fitsFee
    obtain ⟨remaining,remainingWidth,remainingPaid⟩ := ih
      (fun word member => fits word (List.mem_cons_of_mem _ member))
    refine ⟨by simp only [writeWords,encoded,remaining,List.flatMap_cons],?_,?_⟩
    · simp only [writeWords,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · simp only [writeWords,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

private def readWords (n : ℕ) : ℕ → Bits → Read (List (Word n) × Bits)
  | 0,source => (some ([],source),4)
  | k+1,source => do
    let (first,rest) ← BinaryRowFrameCodec.readPrefix n source
    let (words,suffix) ← readWords n k rest
    (some (first :: words,suffix),4)

private theorem readWords_spec {n B : ℕ} (words : List (Word n)) (suffix : Bits)
    (fits : ∀ word ∈ words, word.paid.size ≤ B ∧ word.fee.size ≤ B) :
    (readWords n words.length (words.flatMap AddressedRowFrameWords.encode ++ suffix)).1 =
      some (words,suffix) ∧
    (readWords n words.length (words.flatMap AddressedRowFrameWords.encode ++ suffix)).2 ≤
      words.length*(BinaryRowFrameCodec.budget n B+4)+4 := by
  induction words with
  | nil => simp [readWords]
  | cons first rest ih =>
    obtain ⟨fitsPaid,fitsFee⟩ := fits first (by simp)
    obtain ⟨encoded,paid⟩ := BinaryRowFrameCodec.readPrefix_spec first
      (rest.flatMap AddressedRowFrameWords.encode ++ suffix) fitsPaid fitsFee
    obtain ⟨remaining,remainingPaid⟩ := ih (fun word member => fits word (List.mem_cons_of_mem _ member))
    simp only [List.flatMap_cons,List.append_assoc,List.length_cons,readWords,Bind.bind,Read.bind,
      encoded,remaining,Nat.add_mul,Nat.one_mul,true_and]
    omega

/-- The three row words of one sample form one self-delimited payload. -/
def writePayload {n : ℕ} (frame : Frame n) : Bits × ℕ := writeWords (pack frame)

def readPayload (n : ℕ) (source : Bits) : Read (Frame n) := do
  let (words,suffix) ← readWords n 3 source
  if suffix.isEmpty then
    match restore words with
    | some [frame] => (some frame,8)
    | _ => (none,8)
  else (none,4)

def payloadWidth {R : Type*} [Semiring R] (n B : R) : R :=
  3*AddressedRowFrameWords.width n (n+B+2)

def payloadBudget {R : Type*} [Semiring R] (n B : R) : R :=
  3*(BinaryRowFrameCodec.budget n (n+B+2)+AddressedRowFrameWords.width n (n+B+2)+4)+12

theorem payload_spec {n B : ℕ} (frame : Frame n)
    (fits : frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    (writePayload frame).1.length ≤ payloadWidth n B ∧
    (writePayload frame).2 ≤ payloadBudget n B ∧
    (readPayload n (writePayload frame).1).1 = some frame ∧
    (readPayload n (writePayload frame).1).2 ≤ payloadBudget n B := by
  have count : (pack frame).length = 3 := rfl
  obtain ⟨encoded,width,paid⟩ := writeWords_spec (pack frame) (packed_fit frame fits)
  obtain ⟨decoded,readPaid⟩ := readWords_spec (pack frame) [] (packed_fit frame fits)
  have restored : restore (pack frame) = some [frame] := by
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using restore_packed [frame]
  rw [count] at width paid decoded readPaid
  simp only [List.append_nil] at decoded readPaid
  simp only [writePayload,readPayload,encoded,Bind.bind,Read.bind,decoded,List.isEmpty_nil,ite_true,restored]
  refine ⟨?_,?_,trivial,?_⟩
  · simpa only [encoded,payloadWidth] using width
  · unfold payloadBudget
    omega
  · unfold payloadBudget
    omega

/-- Read the reached number of self-delimited payloads from a concatenated
stream and return the exact remaining bits. -/
def readPayloadStream (n count : ℕ) (source : Bits) : Read (List (Frame n) × Bits) := do
  let (words,suffix) ← readWords n (3*count) source
  ((restore words).map (fun frames => (frames,suffix)),transportFee n count)

private theorem readWords_count {n count : ℕ} {source : Bits} {words : List (Word n)} {suffix : Bits}
    (found : (readWords n count source).1 = some (words,suffix)) : words.length = count := by
  induction count generalizing source words suffix with
  | zero =>
    simp only [readWords,Option.some.injEq,Prod.mk.injEq] at found
    rw [← found.1]
    rfl
  | succ count ih =>
    simp only [readWords,Bind.bind,Read.bind] at found
    cases head : (BinaryRowFrameCodec.readPrefix n source).1 with
    | none => simp only [head,reduceCtorEq] at found
    | some pair =>
      obtain ⟨first,rest⟩ := pair
      simp only [head] at found
      cases tail : (readWords n count rest).1 with
      | none => simp only [tail,reduceCtorEq] at found
      | some pair =>
        obtain ⟨earlier,out⟩ := pair
        simp only [tail,Option.some.injEq,Prod.mk.injEq] at found
        rw [← found.1,List.length_cons,ih tail]

private theorem restore_count {n : ℕ} : ∀ (words : List (Word n)) (frames : List (Frame n)),
    restore words = some frames → words.length = 3*frames.length
  | [],_,found => by
    simp only [restore,Option.some.injEq] at found
    subst_vars
    rfl
  | [_],_,found => by simp only [restore,reduceCtorEq] at found
  | [_,_],_,found => by simp only [restore,reduceCtorEq] at found
  | first::fees::endpoints::tail,frames,found => by
    cases head : restoreOutput first endpoints with
    | none => simp [restore,head] at found
    | some output =>
      cases rest : restore tail with
      | none => simp [restore,head,rest] at found
      | some earlier =>
        simp [restore,head,rest] at found
        rw [← found]
        simp only [List.length_cons]
        have count := restore_count tail earlier rest
        omega

theorem readPayloadStream_count {n count : ℕ} {source suffix : Bits} {frames : List (Frame n)}
    (found : (readPayloadStream n count source).1 = some (frames,suffix)) : frames.length = count := by
  simp only [readPayloadStream,Bind.bind,Read.bind] at found
  cases read : (readWords n (3*count) source).1 with
  | none => simp only [read,reduceCtorEq] at found
  | some pair =>
    obtain ⟨words,tail⟩ := pair
    simp only [read] at found
    cases decoded : restore words with
    | none => simp only [decoded,Option.map_none,reduceCtorEq] at found
    | some earlier =>
      simp only [decoded,Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
      have width := readWords_count read
      have length := restore_count words earlier decoded
      rw [← found.1]
      omega

def payloadStreamBudget {R : Type*} [Semiring R] (n count B : R) : R :=
  3*count*(BinaryRowFrameCodec.budget n (n+B+2)+4)+4+transportFee n count

theorem payloadStreamBudget_count_mono (n B : ℕ) {count upper : ℕ} (bounded : count ≤ upper) :
    payloadStreamBudget n count B ≤ payloadStreamBudget n upper B := by
  unfold payloadStreamBudget transportFee
  gcongr

theorem payloadStreamBudget_mono {n count B n' count' B' : ℕ}
    (dimension : n ≤ n') (length : count ≤ count') (width : B ≤ B') :
    payloadStreamBudget n count B ≤ payloadStreamBudget n' count' B' := by
  unfold payloadStreamBudget transportFee BinaryRowFrameCodec.budget
  gcongr

open Polynomial in
theorem payloadStreamBudget_eval (n count B : Polynomial ℕ) (x : ℕ) :
    (payloadStreamBudget n count B).eval x = payloadStreamBudget (n.eval x) (count.eval x) (B.eval x) := by
  simp [payloadStreamBudget,transportFee,BinaryRowFrameCodec.budget]

private theorem stream_encoding {n B : ℕ} (frames : List (Frame n))
    (fits : ∀ frame ∈ frames, frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    (frames.flatMap pack).flatMap AddressedRowFrameWords.encode = frames.flatMap (fun frame => (writePayload frame).1) := by
  induction frames with
  | nil => rfl
  | cons frame tail ih =>
    obtain ⟨word,_,_⟩ := writeWords_spec (pack frame) (packed_fit frame (fits frame (List.mem_cons_self ..)))
    have rest := ih (fun item member => fits item (List.mem_cons_of_mem _ member))
    simp only [List.flatMap_cons,List.flatMap_append,writePayload,word,rest]

theorem readPayloadStream_spec {n B : ℕ} (frames : List (Frame n)) (suffix : Bits)
    (fits : ∀ frame ∈ frames, frame.selectedFee.size ≤ B ∧ frame.sampleFee.size ≤ B ∧ frame.measuredWork.size ≤ B) :
    let read := readPayloadStream n frames.length (frames.flatMap (fun frame => (writePayload frame).1) ++ suffix)
    read.1 = some (frames,suffix) ∧ read.2 ≤ payloadStreamBudget n frames.length B := by
  let words := frames.flatMap pack
  have encoded : words.flatMap AddressedRowFrameWords.encode = frames.flatMap (fun frame => (writePayload frame).1) :=
    stream_encoding frames fits
  have widths (word : Word n) (present : word ∈ words) : word.paid.size ≤ n+B+2 ∧ word.fee.size ≤ n+B+2 := by
    obtain ⟨frame,known,member⟩ := List.mem_flatMap.mp present
    exact packed_fit frame (fits frame known) word member
  obtain ⟨loaded,paid⟩ := readWords_spec words suffix widths
  have count : words.length = 3*frames.length := packed_count frames
  rw [count,encoded] at loaded paid
  have parsed : restore words = some frames := restore_packed frames
  simp only [readPayloadStream,Bind.bind,Read.bind,loaded,parsed,Option.map_some,true_and]
  exact Nat.add_le_add_right paid _

end DirectedFlowCutGap.AddressedSampleFrameCodec
