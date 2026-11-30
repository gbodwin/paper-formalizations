import DirectedFlowCutGap.AddressedVectorSetup
import DirectedFlowCutGap.EncodedVertexInput

/-! Store the saved mask and both fees of a successful row in an addressed
word. The unread tape belongs to the active continuation. -/
namespace DirectedFlowCutGap.AddressedRowFrameWords

open BinaryArithmetic (Bits value value_bits)
open RetainedGridState (Flags)
open SelfDelimitedWordProgram (encode_length)
open EncodedVertexInput (readWord readWord_prefix)
open Polynomial

structure Frame (n : ℕ) where
  mask : Flags n
  paid : ℕ
  fee : ℕ

private def field := SelfDelimitedWordProgram.encode

def encode {n : ℕ} (frame : Frame n) : Bits :=
  field frame.mask.toList ++ field frame.paid.bits ++ field frame.fee.bits

def decode (n : ℕ) (source : Bits) : Option (Frame n) := do
  let (mask, rest) ← readWord source
  let (paid, rest) ← readWord rest
  let (fee, suffix) ← readWord rest
  if size : mask.length = n then
    if suffix.isEmpty then
      some ⟨⟨mask.toArray, by simpa using size⟩, value paid, value fee⟩
    else none
  else none

theorem decode_encode {n : ℕ} (frame : Frame n) : decode n (encode frame) = some frame := by
  obtain ⟨mask, paid, fee⟩ := frame
  have last : readWord (SelfDelimitedWordProgram.encode fee.bits) = some (fee.bits, []) := by
    simpa only [List.append_nil] using readWord_prefix fee.bits []
  simp [decode, encode, field, List.append_assoc, readWord_prefix, last, value_bits]
  cases mask
  simp

def width {R : Type*} [Semiring R] (n feeWidth : R) : R := 2*n + 4*feeWidth + 3

theorem encode_width {n B : ℕ} (frame : Frame n) (paid : frame.paid.size ≤ B) (fee : frame.fee.size ≤ B) :
    (encode frame).length ≤ width n B := by
  simp only [encode, field, List.length_append, encode_length, Vector.length_toList, width, Nat.size_eq_bits_len]
  omega

private def entries {n : ℕ} (frames : List (Frame n)) : Vector Bits frames.length :=
  ⟨(frames.map encode).toArray, by simp⟩

private theorem getEntry {n : ℕ} (frames : List (Frame n)) (i : Fin frames.length) :
    (entries frames)[i.val] = encode frames[i.val] := by
  simp [entries]

private theorem entryOrder {n : ℕ} (frames : List (Frame n)) :
    (List.finRange frames.length).map (fun i => (entries frames)[i.val]) = frames.map encode := by
  rw [List.finRange, List.map_ofFn]
  change List.ofFn (fun i : Fin frames.length => (entries frames)[i.val]) = _
  rw [← Vector.toList_ofFn, Vector.ofFn_getElem]
  simp [entries]

private theorem readStack {n : ℕ} (frames : List (Frame n)) :
    (frames.map encode).mapM (m := Option) (decode n) = some frames := by
  induction frames with
  | nil => rfl
  | cons head tail previous => simp [decode_encode, previous]

def run {n : ℕ} (frames : List (Frame n)) : Option (List (Frame n) × ℕ) := do
  let (words, work) ← AddressedVectorSetup.readMany [] (entries frames) (List.finRange frames.length) []
  let restored ← words.mapM (decode n)
  pure (restored, work)

def budget {R : Type*} [Semiring R] (n count feeWidth : R) : R :=
  AddressedVectorSetup.readManyBudget count count (count+1) (width n feeWidth)

theorem budget_count_mono (n feeWidth : ℕ) {c d : ℕ} (size : c ≤ d) :
    budget n c feeWidth ≤ budget n d feeWidth := by
  unfold budget AddressedVectorSetup.readManyBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

theorem run_spec {n B : ℕ} (frames : List (Frame n))
    (fits : ∀ frame ∈ frames, frame.paid.size ≤ B ∧ frame.fee.size ≤ B) :
    ∃ work ≤ budget n frames.length B, run frames = some (frames, work) := by
  have fields (i : Fin frames.length) : ((entries frames)[i.val]).length ≤ width n B := by
    rw [getEntry]
    obtain ⟨paid, fee⟩ := fits frames[i.val] (List.getElem_mem i.isLt)
    exact encode_width _ paid fee
  obtain ⟨work, paid, ready⟩ := AddressedVectorSetup.readMany_spec [] (entries frames)
    (List.finRange frames.length) [] (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) fields
  rw [entryOrder] at ready
  rw [List.length_finRange] at paid
  refine ⟨work, paid, ?_⟩
  unfold run
  rw [ready]
  change ((frames.map encode).mapM (m := Option) (decode n)).bind (fun out => some (out, work)) = _
  rw [readStack]
  rfl

theorem budget_eval (n count feeWidth : Polynomial ℕ) (x : ℕ) :
    (budget n count feeWidth).eval x = budget (n.eval x) (count.eval x) (feeWidth.eval x) := by
  simp only [budget, width, AddressedVectorSetup.readManyBudget_eval, eval_add, eval_mul, eval_ofNat, eval_one]

end DirectedFlowCutGap.AddressedRowFrameWords
