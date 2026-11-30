import DirectedFlowCutGap.AddressedRowFrameWords
import DirectedFlowCutGap.DirectNaturalView
import DirectedFlowCutGap.PhysicalCoverAccess

/-! Emit and read the three fields of a saved row with an explicit binary
charge for the delimiters, counter conversions, and mask preparation. -/
namespace DirectedFlowCutGap.BinaryRowFrameCodec

open AddressedRowFrameWords (Frame)
open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open SelfDelimitedWordProgram (encode)
open Polynomial

private def emitWord (suffix : Bits) : Bits → Bits × ℕ
  | [] => (false :: suffix, 2)
  | b :: rest =>
    let next := emitWord suffix rest
    (true :: b :: next.1, next.2+4)

private theorem emitWord_exact (word suffix : Bits) :
    emitWord suffix word = (encode word ++ suffix, 4*word.length+2) := by
  induction word with
  | nil => rfl
  | cons bit rest ih =>
    simp only [emitWord, ih, encode, List.cons_append, List.length_cons]
    congr 1

private def readWord : Bits → Read (Bits × Bits)
  | false :: rest => (some ([], rest), 2)
  | true :: b :: rest =>
    let next := readWord rest
    (next.1.map (fun (word, suffix) => (b :: word, suffix)), next.2+4)
  | _ => (none, 2)

private theorem readWord_exact (word suffix : Bits) :
    readWord (encode word ++ suffix) = (some (word, suffix), 4*word.length+2) := by
  induction word with
  | nil => rfl
  | cons bit rest ih =>
    simp only [encode, List.cons_append, readWord, ih, Option.map_some, List.length_cons]
    congr 1

def write {n : ℕ} (frame : Frame n) : Bits × ℕ :=
  let paid := DirectNaturalView.encode frame.paid
  let fee := DirectNaturalView.encode frame.fee
  let last := emitWord [] fee.1
  let middle := emitWord last.1 paid.1
  let first := emitWord middle.1 frame.mask.toList
  (first.1, paid.2+fee.2+last.2+middle.2+first.2+4*n+8)

def read (n : ℕ) (source : Bits) : Read (Frame n) := do
  let (mask, more) ← readWord source
  let (first, more) ← readWord more
  let (second, suffix) ← readWord more
  if size : mask.length = n then
    if suffix.isEmpty then
      let paid := DirectNaturalView.decode first
      let fee := DirectNaturalView.decode second
      (some ⟨⟨mask.toArray, by simpa using size⟩, paid.1, fee.1⟩, paid.2+fee.2+8*n+12)
    else (none, 4)
  else (none, 4)

def budget {R : Type*} [Semiring R] (n feeWidth : R) : R :=
  32*(feeWidth+1)^2+12*n+8*feeWidth+24

theorem write_spec {n B : ℕ} (frame : Frame n) (paid : frame.paid.size ≤ B) (fee : frame.fee.size ≤ B) :
    (write frame).1 = AddressedRowFrameWords.encode frame ∧ (write frame).2 ≤ budget n B := by
  have word : ∀ a : ℕ, a.size ≤ B → (DirectNaturalView.encode a).2 ≤ 16*(B+1)^2 := by
    intro a fit
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid a).trans (by gcongr)
  have charge₁ := word frame.paid paid
  have charge₂ := word frame.fee fee
  simp only [write, emitWord_exact, List.append_nil, Vector.length_toList, DirectNaturalView.encode_eq,
    BinaryNaturalView.encode_bits, Nat.size_eq_bits_len] at charge₁ charge₂ ⊢
  refine ⟨?_, ?_⟩
  · simp only [AddressedRowFrameWords.encode, List.append_assoc]
    rfl
  · unfold budget
    omega

theorem read_spec {n B : ℕ} (frame : Frame n) (paid : frame.paid.size ≤ B) (fee : frame.fee.size ≤ B) :
    (read n (AddressedRowFrameWords.encode frame)).1 = some frame ∧
      (read n (AddressedRowFrameWords.encode frame)).2 ≤ budget n B := by
  obtain ⟨mask, first, last⟩ := frame
  change first.size ≤ B at paid
  change last.size ≤ B at fee
  have final : readWord (encode last.bits) = (some (last.bits, []), 4*last.bits.length+2) := by
    simpa only [List.append_nil] using readWord_exact last.bits []
  have firstCost := (BinaryNaturalView.decode_paid first.bits).trans
    (show 16*(first.bits.length+1)^2 ≤ 16*(B+1)^2 from by
      rw [Nat.size_eq_bits_len]
      gcongr)
  have lastCost := (BinaryNaturalView.decode_paid last.bits).trans
    (show 16*(last.bits.length+1)^2 ≤ 16*(B+1)^2 from by
      rw [Nat.size_eq_bits_len]
      gcongr)
  let input := encode mask.toList ++ encode first.bits ++ encode last.bits
  change (read n input).1 = some ⟨mask, first, last⟩ ∧ (read n input).2 ≤ _
  simp [read, input, List.append_assoc, readWord_exact, final,
    Bind.bind, Read.bind, DirectNaturalView.decode_eq, BinaryNaturalView.decode_value,
    BinaryArithmetic.value_bits, Nat.size_eq_bits_len]
  refine ⟨?_, ?_⟩
  · cases mask
    simp
  · unfold budget
    omega

private def writeFrames {n : ℕ} : List (Frame n) → List Bits × ℕ
  | [] => ([], 4)
  | first :: rest =>
    let head := write first
    let tail := writeFrames rest
    (head.1 :: tail.1, head.2+tail.2+8)

private theorem writeFrames_value {n : ℕ} (frames : List (Frame n)) :
    (writeFrames frames).1 = frames.map AddressedRowFrameWords.encode := by
  induction frames with
  | nil => rfl
  | cons first rest previous =>
    have field := (write_spec first (le_max_left first.paid.size first.fee.size) (le_max_right ..)).1
    simp only [writeFrames, field, previous, List.map_cons]

private theorem writeFrames_paid {n B : ℕ} (frames : List (Frame n))
    (fits : ∀ f ∈ frames, f.paid.size ≤ B ∧ f.fee.size ≤ B) :
    (writeFrames frames).2 ≤ frames.length*(budget n B+8)+4 := by
  induction frames with
  | nil => simp [writeFrames]
  | cons first rest ih =>
    obtain ⟨a, b⟩ := fits first (List.mem_cons_self ..)
    have head := (write_spec first a b).2
    have tail := ih (fun f mem => fits f (List.mem_cons_of_mem _ mem))
    simp only [writeFrames, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def readFrames (n : ℕ) : List Bits → Read (List (Frame n))
  | [] => (some [], 4)
  | word :: rest =>
    let decoded : Read (List (Frame n)) := do
      let first ← read n word
      let later ← readFrames n rest
      pure (first :: later)
    (decoded.1, decoded.2+8)

private theorem readFrames_spec {n B : ℕ} (frames : List (Frame n))
    (fits : ∀ f ∈ frames, f.paid.size ≤ B ∧ f.fee.size ≤ B) :
    let out := readFrames n (frames.map AddressedRowFrameWords.encode)
    out.1 = some frames ∧ out.2 ≤ frames.length*(budget n B+8)+4 := by
  induction frames with
  | nil => exact ⟨rfl, by simp [readFrames]⟩
  | cons first rest ih =>
    obtain ⟨a, b⟩ := fits first (List.mem_cons_self ..)
    obtain ⟨head, headPaid⟩ := read_spec first a b
    obtain ⟨tail, tailPaid⟩ := ih (fun f mem => fits f (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons, readFrames, Bind.bind, Read.bind, head, tail, Pure.pure,
      List.length_cons, Nat.add_mul, Nat.one_mul, true_and]
    omega

private def prepared {n : ℕ} (frames : List (Frame n)) : Vector Bits frames.length :=
  ⟨(writeFrames frames).1.toArray, by simp [writeFrames_value]⟩

private theorem prepared_words {n : ℕ} (frames : List (Frame n)) :
    (List.finRange frames.length).map (fun i => (prepared frames)[i.val]) =
      frames.map AddressedRowFrameWords.encode := by
  rw [List.finRange, List.map_ofFn]
  change List.ofFn (fun i : Fin frames.length => (prepared frames)[i.val]) = _
  rw [← Vector.toList_ofFn, Vector.ofFn_getElem]
  simp [prepared, writeFrames_value]

/-- Encode the reached frames, store and read their actual words, then
decode the returned fields while charging each stage. -/
def run {n : ℕ} (frames : List (Frame n)) : Option (List (Frame n) × ℕ) := do
  let written := writeFrames frames
  let packed : Vector Bits frames.length := ⟨written.1.toArray, by simp [written, writeFrames_value]⟩
  let (words, located) ← AddressedVectorSetup.readMany [] packed (List.finRange frames.length) []
  let decoded := readFrames n words
  decoded.1.map (fun out => (out, written.2+located+decoded.2+8*frames.length+12))

def runBudget {R : Type*} [Semiring R] (n count feeWidth : R) : R :=
  AddressedRowFrameWords.budget n count feeWidth+2*(count*(budget n feeWidth+8)+4)+8*count+12

theorem runBudget_mono {n count width n' count' width' : ℕ}
    (dimension : n ≤ n') (frames : count ≤ count') (fees : width ≤ width') :
    runBudget n count width ≤ runBudget n' count' width' := by
  unfold runBudget budget AddressedRowFrameWords.budget AddressedRowFrameWords.width
    AddressedVectorSetup.readManyBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

theorem runBudget_count_mono (n feeWidth : ℕ) {c d : ℕ} (size : c ≤ d) :
    runBudget n c feeWidth ≤ runBudget n d feeWidth :=
  runBudget_mono le_rfl size le_rfl

theorem runBudget_width_mono (n count : ℕ) {a b : ℕ} (size : a ≤ b) :
    runBudget n count a ≤ runBudget n count b :=
  runBudget_mono le_rfl le_rfl size

theorem runBudget_eval (n count feeWidth : Polynomial ℕ) (x : ℕ) :
    (runBudget n count feeWidth).eval x = runBudget (n.eval x) (count.eval x) (feeWidth.eval x) := by
  simp only [runBudget, AddressedRowFrameWords.budget_eval, budget, eval_add, eval_mul,
    eval_pow, eval_one, eval_ofNat]

theorem run_spec {n B : ℕ} (frames : List (Frame n))
    (fits : ∀ f ∈ frames, f.paid.size ≤ B ∧ f.fee.size ≤ B) :
    ∃ work ≤ runBudget n frames.length B, run frames = some (frames, work) := by
  have fields (i : Fin frames.length) : ((prepared frames)[i.val]).length ≤ AddressedRowFrameWords.width n B := by
    obtain ⟨paid, fee⟩ := fits frames[i.val] (List.getElem_mem i.isLt)
    simpa [prepared, writeFrames_value] using AddressedRowFrameWords.encode_width frames[i.val] paid fee
  obtain ⟨located, locationPaid, ready⟩ := AddressedVectorSetup.readMany_spec [] (prepared frames)
    (List.finRange frames.length) [] (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) fields
  rw [prepared_words] at ready
  rw [List.length_finRange] at locationPaid
  obtain ⟨decoded, decodePaid⟩ := readFrames_spec frames fits
  let writePaid := writeFrames_paid frames fits
  let encoded := frames.map AddressedRowFrameWords.encode
  let total := (writeFrames frames).2+located+(readFrames n encoded).2+8*frames.length+12
  refine ⟨total, ?_, ?_⟩
  · unfold total encoded runBudget AddressedRowFrameWords.budget
    omega
  · unfold run
    change (AddressedVectorSetup.readMany [] (prepared frames) (List.finRange frames.length) []).bind _ = _
    rw [ready]
    change (readFrames n encoded).1.map (fun out => (out, total)) = _
    rw [decoded]
    rfl

/-- Decode one row frame and return the rest of its addressed payload. -/
def readPrefix (n : ℕ) (source : Bits) : Read (Frame n × Bits) := do
  let (mask, more) ← readWord source
  let (first, more) ← readWord more
  let (second, suffix) ← readWord more
  if size : mask.length = n then
    let paid := DirectNaturalView.decode first
    let fee := DirectNaturalView.decode second
    (some (⟨⟨mask.toArray, by simpa using size⟩, paid.1, fee.1⟩, suffix), paid.2+fee.2+8*n+12)
  else (none, 4)

theorem readPrefix_spec {n B : ℕ} (frame : Frame n) (suffix : Bits)
    (paid : frame.paid.size ≤ B) (fee : frame.fee.size ≤ B) :
    (readPrefix n (AddressedRowFrameWords.encode frame ++ suffix)).1 = some (frame,suffix) ∧
      (readPrefix n (AddressedRowFrameWords.encode frame ++ suffix)).2 ≤ budget n B := by
  obtain ⟨mask, first, last⟩ := frame
  change first.size ≤ B at paid
  change last.size ≤ B at fee
  have firstCost := (BinaryNaturalView.decode_paid first.bits).trans
    (show 16*(first.bits.length+1)^2 ≤ 16*(B+1)^2 from by
      rw [Nat.size_eq_bits_len]
      gcongr)
  have lastCost := (BinaryNaturalView.decode_paid last.bits).trans
    (show 16*(last.bits.length+1)^2 ≤ 16*(B+1)^2 from by
      rw [Nat.size_eq_bits_len]
      gcongr)
  let input := encode mask.toList ++ encode first.bits ++ encode last.bits ++ suffix
  change (readPrefix n input).1 = some (⟨mask, first, last⟩,suffix) ∧ (readPrefix n input).2 ≤ _
  simp [readPrefix, input, List.append_assoc, readWord_exact,
    Bind.bind, Read.bind, DirectNaturalView.decode_eq, BinaryNaturalView.decode_value,
    BinaryArithmetic.value_bits, Nat.size_eq_bits_len]
  refine ⟨?_, ?_⟩
  · cases mask
    simp
  · unfold budget
    omega

end DirectedFlowCutGap.BinaryRowFrameCodec
