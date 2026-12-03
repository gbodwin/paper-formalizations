import DirectedFlowCutGap.MeasuredGroupedCutMask
import DirectedFlowCutGap.MeasuredPairedOutputCodec

/-! Write the grouped sampler's literal frame. The format distinguishes a
completed cut, bounded rejection, and exhaustion of the supplied tape. -/
namespace DirectedFlowCutGap.MeasuredGroupedDrawFrame

open BinaryArithmetic (Bits value)
open BinaryNaturalView (encode_bits encode_value encode_paid)
open RetainedGridState (PairFlags)

abbrev Outcome (n : Nat) := Option ((Option (PairFlags n) × Nat) × (Bits × Nat))
abbrev Frame := Σ n, Outcome n

private def word (rest : Bits) : Bits → Bits × Nat
  | [] => (false::rest,2)
  | b::more =>
    let suffix := word rest more
    (true::b::suffix.1,suffix.2+4)

private theorem word_spec (bits rest : Bits) :
    word rest bits = (SelfDelimitedWordProgram.encode bits++rest,4*bits.length+2) := by
  induction bits with
  | nil => rfl
  | cons b more ih =>
    simp only [word,ih,SelfDelimitedWordProgram.encode,List.cons_append,List.length_cons]
    congr 1

private def number (n : Nat) (rest : Bits) : Bits × Nat :=
  let bits := BinaryNaturalView.encode n
  let field := word rest bits.1
  (field.1,bits.2+field.2+4)

private def readNumber (data : Bits) : Option (Nat × Bits) :=
  (EncodedVertexInput.readWord data).map fun (bits,rest) => (value bits,rest)

private theorem number_roundtrip (n : Nat) (rest : Bits) :
    readNumber (number n rest).1 = some (n,rest) := by
  simp only [readNumber,number,word_spec,EncodedVertexInput.readWord_prefix,encode_value,Option.map_some]

private def numberBudget (width : Nat) : Nat := 16*(width+1)^2+4*width+6

private theorem number_paid {n width : Nat} (fits : n.size ≤ width) (rest : Bits) :
    (number n rest).2 ≤ numberBudget width := by
  have enc := (encode_paid n).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right fits 1) 2))
  simp only [number,word_spec,encode_bits,Nat.size_eq_bits_len]
  unfold numberBudget
  omega

private def counters (fee used : Nat) (rest : Bits × Nat) : Bits × Nat :=
  let uses := number used rest.1
  let cost := number fee uses.1
  (cost.1,rest.2+uses.2+cost.2)

private def readCounters (data : Bits) : Option (Nat × Nat × Bits) := do
  let (paid,rest) ← readNumber data
  let (used,suffix) ← readNumber rest
  pure (paid,used,suffix)

private theorem counters_roundtrip (fee used : Nat) (rest : Bits × Nat) :
    readCounters (counters fee used rest).1 = some (fee,used,rest.1) := by
  simp [readCounters,counters,number_roundtrip]

private theorem counters_paid {fee used width : Nat} (feeFit : fee.size ≤ width) (usedFit : used.size ≤ width)
    (rest : Bits × Nat) : (counters fee used rest).2 ≤ rest.2+2*numberBudget width := by
  have first := number_paid usedFit rest.1
  have last := number_paid feeFit (number used rest.1).1
  change rest.2+(number used rest.1).2+(number fee (number used rest.1).1).2 ≤ _
  omega

def encode (frame : Frame) : Bits × Nat :=
  match frame with
  | ⟨n,none⟩ =>
    let dim := number n []
    (false::dim.1,dim.2+4)
  | ⟨n,some ((none,fee),(rest,used))⟩ =>
    let body := counters fee used (number n rest)
    (true::false::body.1,body.2+6)
  | ⟨n,some ((some flags,fee),(rest,used))⟩ =>
    let body := counters fee used (MeasuredPairedOutputCodec.edge ⟨n,.cut flags,rest⟩)
    (true::true::body.1,body.2+6)

def decode : Bits → Option Frame
  | false::payload => do
    let (n,rest) ← readNumber payload
    if rest.isEmpty then some ⟨n,none⟩ else none
  | true::false::payload => do
    let (fee,used,body) ← readCounters payload
    let (n,rest) ← readNumber body
    some ⟨n,some ((none,fee),(rest,used))⟩
  | true::true::payload => do
    let (fee,used,body) ← readCounters payload
    match MeasuredPairedOutputCodec.readEdge body with
    | some ⟨n,.cut flags,rest⟩ => some ⟨n,some ((some flags,fee),(rest,used))⟩
    | _ => none
  | [] | [true] => none

theorem decode_encode (frame : Frame) : decode (encode frame).1 = some frame := by
  obtain ⟨n,draw⟩ := frame
  cases draw with
  | none => simp [encode,decode,number_roundtrip]
  | some result =>
    obtain ⟨⟨cut,fee⟩,rest,used⟩ := result
    cases cut with
    | none => simp [encode,decode,counters_roundtrip,number_roundtrip]
    | some flags => simp [encode,decode,counters_roundtrip,MeasuredPairedOutputCodec.edge_spec]

def budget (vertices width : Nat) : Nat :=
  MeasuredPairedOutputCodec.budget vertices+numberBudget vertices+2*numberBudget width+6

theorem encode_paid {frame : Frame} {vertices width : Nat} (dimension : frame.1 ≤ vertices)
    (fits : ∀ cut fee tape used, frame.2 = some ((cut,fee),(tape,used)) → fee.size ≤ width ∧ used.size ≤ width) :
    (encode frame).2 ≤ budget vertices width := by
  obtain ⟨n,draw⟩ := frame
  have cap := (BinaryNaturalOperations.size_le_self n).trans dimension
  cases draw with
  | none =>
    have dim := number_paid cap []
    change (number n []).2+4 ≤ _
    unfold budget
    omega
  | some result =>
    obtain ⟨⟨cut,fee⟩,rest,used⟩ := result
    obtain ⟨feeFit,usedFit⟩ := fits cut fee rest used rfl
    cases cut with
    | none =>
      have metadata := counters_paid feeFit usedFit (number n rest)
      have dim := number_paid cap rest
      change (counters fee used (number n rest)).2+6 ≤ _
      unfold budget
      omega
    | some flags =>
      let payload := MeasuredPairedOutputCodec.edge ⟨n,.cut flags,rest⟩
      have metadata := counters_paid feeFit usedFit payload
      have body : payload.2 ≤ MeasuredPairedOutputCodec.budget vertices :=
        (MeasuredPairedOutputCodec.edge_paid ⟨n,.cut flags,rest⟩).trans
          (MeasuredPairedOutputCodec.budget_mono dimension)
      change (counters fee used payload).2+6 ≤ _
      unfold budget
      omega

private def appendPayload (rest : Bits) : Bits → Bits × Nat
  | [] => (rest,2)
  | bit::tail =>
    let appended := appendPayload rest tail
    (bit::appended.1,appended.2+4)

private theorem appendPayload_spec (rest payload : Bits) :
    appendPayload rest payload = (payload++rest,4*payload.length+2) := by
  induction payload with
  | nil => rfl
  | cons bit tail ih =>
    simp only [appendPayload,ih,List.cons_append,List.length_cons,Prod.mk.injEq,true_and]
    omega

def encodeCutPayload (payload : Bits) (fee used : Nat) (rest : Bits) : Bits × Nat :=
  let copied := appendPayload rest payload
  let body := counters fee used copied
  (true::true::body.1,body.2+6)

theorem encodeCutPayload_value {n : Nat} (flags : PairFlags n) (fee used : Nat) (rest : Bits) :
    (encodeCutPayload (MeasuredPairedOutputCodec.edge ⟨n,.cut flags,[]⟩).1 fee used rest).1 =
      (encode ⟨n,some ((some flags,fee),(rest,used))⟩).1 := by
  simp only [encodeCutPayload,encode,appendPayload_spec,counters,← MeasuredPairedOutputCodec.edge_cut_suffix]

def cutPayloadBudget (payloadWidth counterWidth : Nat) : Nat :=
  4*payloadWidth+2*numberBudget counterWidth+8

theorem encodeCutPayload_paid (payload : Bits) (fee used : Nat) (rest : Bits)
    {payloadWidth counterWidth : Nat} (payloadFits : payload.length ≤ payloadWidth)
    (feeFits : fee.size ≤ counterWidth) (usedFits : used.size ≤ counterWidth) :
    (encodeCutPayload payload fee used rest).2 ≤ cutPayloadBudget payloadWidth counterWidth := by
  have paid := counters_paid feeFits usedFits (appendPayload rest payload)
  rw [appendPayload_spec] at paid
  simp only [encodeCutPayload,appendPayload_spec]
  unfold cutPayloadBudget
  omega

theorem budget_mono {n m w W : Nat} (dimension : n ≤ m) (width : w ≤ W) :
    budget n w ≤ budget m W := by
  have paired := MeasuredPairedOutputCodec.budget_mono dimension
  unfold budget numberBudget
  gcongr

theorem cutPayloadBudget_mono {d D w W : Nat} (payload : d ≤ D) (counters : w ≤ W) :
    cutPayloadBudget d w ≤ cutPayloadBudget D W := by
  unfold cutPayloadBudget numberBudget
  gcongr

end DirectedFlowCutGap.MeasuredGroupedDrawFrame
