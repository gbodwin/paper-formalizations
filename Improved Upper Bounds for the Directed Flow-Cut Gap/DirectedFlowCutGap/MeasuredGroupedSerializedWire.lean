import DirectedFlowCutGap.MeasuredOrientedFamilyWire
import DirectedFlowCutGap.MeasuredGroupedDrawFrame

/-! Write the selected original cut and its draw observations to a literal
frame without enumerating a quotient finite set. -/
namespace DirectedFlowCutGap.MeasuredGroupedSerializedWire

open BinaryArithmetic (Bits)
open MeasuredOrientedFamilyWire (RowDraw drawRowsOnSource drawEdges)
open MeasuredGroupedDrawFrame (Frame Outcome)
open RetainedGridState (PairFlags)

private def prepare {n : Nat} : RowDraw n → Outcome n × Nat
  | none => (none,4)
  | some ((none,fee),tape) => (some ((none,fee),tape),4)
  | some ((some cut,fee),tape) =>
    let flags := MeasuredGroupedCutMask.mask cut.arcs
    (some ((some flags.1,fee),tape),flags.2+4)

private def observe (frame : Frame) : Σ n, GroupedEdgeFairTape.Draw n :=
  ⟨frame.1,frame.2.map fun ((cut,fee),tape) =>
    ((cut.map EncodedEdgeRounding.selectedEdges,fee),tape)⟩

private theorem prepare_value {n : Nat} (result : RowDraw n) :
    observe ⟨n,(prepare result).1⟩ = ⟨n,drawEdges result⟩ := by
  cases result with
  | none => rfl
  | some value =>
    obtain ⟨⟨cut,fee⟩,tape⟩ := value
    cases cut with
    | none => rfl
    | some cut =>
      simp only [observe,prepare,drawEdges,Option.map_some,MeasuredGroupedCutMask.mask_value,
        DirectDemandWire.mask_edges,GroupedCutRows.edges_toFinset]

private theorem prepare_paid {n : Nat} (result : RowDraw n) :
    (prepare result).2 ≤ MeasuredGroupedCutMask.maskBudget n+4 := by
  cases result with
  | none => simp [prepare]
  | some value =>
    obtain ⟨⟨cut,fee⟩,tape⟩ := value
    cases cut with
    | none => simp [prepare]
    | some cut => exact Nat.add_le_add_right (MeasuredGroupedCutMask.mask_paid cut.arcs cut.length_le) 4

private theorem prepare_metadata {n : Nat} (result : RowDraw n) {cut fee rest used}
    (seen : (prepare result).1 = some ((cut,fee),(rest,used))) :
    ∃ row, result = some ((row,fee),(rest,used)) := by
  cases result with
  | none => simp [prepare] at seen
  | some value =>
    obtain ⟨⟨row,oldFee⟩,tape,count⟩ := value
    cases row <;> simp_all [prepare]

def run (source : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  let reached := drawRowsOnSource source trials tape
  match reached.1 with
  | none => (none,reached.2+4)
  | some ⟨n,draw⟩ =>
    let payload := prepare draw
    let encoded := MeasuredGroupedDrawFrame.encode ⟨n,payload.1⟩
    (some encoded.1,reached.2+payload.2+encoded.2+4)

def decode (frame : Bits) : Option (Σ n, GroupedEdgeFairTape.Draw n) :=
  (MeasuredGroupedDrawFrame.decode frame).map observe

/-- Write an already selected retained row with its complete tape outcome. -/
def writeRowDraw {n : Nat} (draw : RowDraw n) : Bits × Nat :=
  let payload := prepare draw
  let encoded := MeasuredGroupedDrawFrame.encode ⟨n,payload.1⟩
  (encoded.1,payload.2+encoded.2)

theorem writeRowDraw_value {n : Nat} (draw : RowDraw n) :
    decode (writeRowDraw draw).1 = some ⟨n,drawEdges draw⟩ := by
  simp [writeRowDraw,decode,MeasuredGroupedDrawFrame.decode_encode,prepare_value]

theorem writeRowDraw_paid {n vertices width : Nat} (draw : RowDraw n) (dimension : n ≤ vertices)
    (fields : ∀ cut fee rest used, draw = some ((cut,fee),(rest,used)) →
      fee.size ≤ width ∧ used.size ≤ width) :
    (writeRowDraw draw).2 ≤ MeasuredGroupedCutMask.maskBudget vertices+
      MeasuredGroupedDrawFrame.budget vertices width+4 := by
  have prepared := (prepare_paid draw).trans
    (Nat.add_le_add_right (MeasuredGroupedCutMask.maskBudget_mono dimension) 4)
  have fits (cut : Option (PairFlags n)) (fee : Nat) (rest : Bits) (used : Nat)
      (seen : (prepare draw).1 = some ((cut,fee),(rest,used))) :
      fee.size ≤ width ∧ used.size ≤ width := by
    obtain ⟨row,found⟩ := prepare_metadata draw seen
    exact fields row fee rest used found
  have encoded := MeasuredGroupedDrawFrame.encode_paid (frame := ⟨n,(prepare draw).1⟩) dimension fits
  change (prepare draw).2+(MeasuredGroupedDrawFrame.encode ⟨n,(prepare draw).1⟩).2 ≤ _
  omega

theorem run_value (source : Bits) (trials : Nat) (tape : Bits) :
    (run source trials tape).1.bind decode = (MeasuredOrientedFamilyWire.drawOnSource source trials tape).1 := by
  rw [MeasuredOrientedFamilyWire.drawRowsOnSource_refines]
  unfold run
  dsimp only
  cases (drawRowsOnSource source trials tape).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,draw⟩ := result
    simp [decode,MeasuredGroupedDrawFrame.decode_encode,prepare_value]

def budget (bits trials tapeLength : Nat) : Nat :=
  let draw := MeasuredOrientedFamilyWire.drawBudget bits trials
  draw+MeasuredGroupedCutMask.maskBudget bits+
    MeasuredGroupedDrawFrame.budget bits (draw+tapeLength)+8

theorem run_paid (source : Bits) (trials : Nat) (tape : Bits) :
    (run source trials tape).2 ≤ budget source.length trials tape.length := by
  have drew := MeasuredOrientedFamilyWire.drawRowsOnSource_paid source trials tape
  unfold run
  dsimp only
  split
  · unfold budget
    dsimp only
    omega
  · rename_i n draw returned
    let cap := MeasuredOrientedFamilyWire.drawBudget source.length trials
    have vertices := MeasuredOrientedFamilyWire.drawRowsOnSource_dimension returned
    have payload := (prepare_paid draw).trans (Nat.add_le_add_right (MeasuredGroupedCutMask.maskBudget_mono vertices) 4)
    have fit (cut : Option (PairFlags n)) (fee : Nat) (rest : Bits) (used : Nat)
        (seen : (prepare draw).1 = some ((cut,fee),(rest,used))) :
        fee.size ≤ cap+tape.length ∧ used.size ≤ cap+tape.length := by
      obtain ⟨row,equality⟩ := prepare_metadata draw seen
      rw [equality] at returned
      obtain ⟨paid,_,usedBound⟩ := MeasuredOrientedFamilyWire.drawRowsOnSource_metadata returned
      refine ⟨(BinaryNaturalOperations.size_le_self fee).trans (paid.trans ?_),
        (BinaryNaturalOperations.size_le_self used).trans (usedBound.trans ?_)⟩
      · exact Nat.le_add_right cap _
      · exact Nat.le_add_left _ cap
    have write := MeasuredGroupedDrawFrame.encode_paid (frame:=⟨n,(prepare draw).1⟩) vertices fit
    change (drawRowsOnSource source trials tape).2+(prepare draw).2+
      (MeasuredGroupedDrawFrame.encode ⟨n,(prepare draw).1⟩).2+4 ≤ _
    change _ ≤ cap+MeasuredGroupedCutMask.maskBudget source.length+
      MeasuredGroupedDrawFrame.budget source.length (cap+tape.length)+8
    change (drawRowsOnSource source trials tape).2 ≤ cap at drew
    omega

def cutPayload {n : Nat} (cut : GroupedCutRows n) : Bits × Nat :=
  let flags := MeasuredGroupedCutMask.mask cut.arcs
  let body := MeasuredPairedOutputCodec.edge ⟨n,.cut flags.1,[]⟩
  (body.1,flags.2+body.2+4)

def cutPayloadBudget (n : Nat) : Nat :=
  MeasuredGroupedCutMask.maskBudget n+MeasuredPairedOutputCodec.budget n+4

theorem cutPayload_spec {n : Nat} (cut : GroupedCutRows n) :
    (cutPayload cut).1.length ≤ n*(2*n+3)+3 ∧ (cutPayload cut).2 ≤ cutPayloadBudget n := by
  let flags := MeasuredGroupedCutMask.mask cut.arcs
  exact ⟨MeasuredPairedOutputCodec.edge_cut_prefix_length flags.1,
    Nat.add_le_add_right (Nat.add_le_add (MeasuredGroupedCutMask.mask_paid cut.arcs cut.length_le)
      (MeasuredPairedOutputCodec.edge_paid ⟨n,.cut flags.1,[]⟩)) 4⟩

abbrev PayloadDraw := Option ((Option Bits × Nat) × EncodedSolverBits.Tape)

def writePayloadDraw (n : Nat) : PayloadDraw → Bits × Nat
  | none => MeasuredGroupedDrawFrame.encode ⟨n,none⟩
  | some ((none,fee),trace) => MeasuredGroupedDrawFrame.encode ⟨n,some ((none,fee),trace)⟩
  | some ((some payload,fee),(rest,used)) => MeasuredGroupedDrawFrame.encodeCutPayload payload fee used rest

theorem writePayloadDraw_value {n : Nat} (draw : RowDraw n) :
    (writePayloadDraw n (draw.map fun received =>
      ((received.1.1.map fun cut => (cutPayload cut).1,received.1.2),received.2))).1 =
      (writeRowDraw draw).1 := by
  cases draw with
  | none => rfl
  | some outcome =>
    obtain ⟨⟨selected,fee⟩,rest,used⟩ := outcome
    cases selected with
    | none => rfl
    | some cut =>
      exact MeasuredGroupedDrawFrame.encodeCutPayload_value (MeasuredGroupedCutMask.mask cut.arcs).1 fee used rest

def payloadDrawBudget (n wordWidth counterWidth : Nat) : Nat :=
  MeasuredGroupedDrawFrame.budget n counterWidth+MeasuredGroupedDrawFrame.cutPayloadBudget wordWidth counterWidth

theorem writePayloadDraw_paid {n wordWidth counterWidth : Nat} (draw : PayloadDraw)
    (fields : ∀ cut fee rest used, draw = some ((cut,fee),(rest,used)) →
      (∀ body ∈ cut, body.length ≤ wordWidth) ∧ fee.size ≤ counterWidth ∧ used.size ≤ counterWidth) :
    (writePayloadDraw n draw).2 ≤ payloadDrawBudget n wordWidth counterWidth := by
  cases draw with
  | none =>
    have empty : ∀ cut fee rest used, (none : Outcome n) = some ((cut,fee),(rest,used)) →
        fee.size ≤ counterWidth ∧ used.size ≤ counterWidth := by
      simp
    exact (MeasuredGroupedDrawFrame.encode_paid (frame := ⟨n,none⟩) (Nat.le_refl n) empty).trans
      (Nat.le_add_right _ _)
  | some outcome =>
    obtain ⟨⟨selected,fee⟩,rest,used⟩ := outcome
    cases selected with
    | none =>
      have counters : ∀ cut fee' rest' used',
          (some ((none,fee),(rest,used)) : Outcome n) = some ((cut,fee'),(rest',used')) →
          fee'.size ≤ counterWidth ∧ used'.size ≤ counterWidth := by
        intro cut fee' rest' used' same
        simp only [Option.some.injEq,Prod.mk.injEq] at same
        obtain ⟨⟨_,rfl⟩,rfl,rfl⟩ := same
        exact (fields none fee rest used rfl).2
      exact (MeasuredGroupedDrawFrame.encode_paid (frame := ⟨n,some ((none,fee),(rest,used))⟩)
        (Nat.le_refl n) counters).trans (Nat.le_add_right _ _)
    | some payload =>
      obtain ⟨body,feeWidth,usedWidth⟩ := fields (some payload) fee rest used rfl
      exact (MeasuredGroupedDrawFrame.encodeCutPayload_paid payload fee used rest
        (body payload (by simp)) feeWidth usedWidth).trans (Nat.le_add_left _ _)

theorem cutPayloadBudget_mono {n m : Nat} (dimension : n ≤ m) :
    cutPayloadBudget n ≤ cutPayloadBudget m := by
  exact Nat.add_le_add_right (Nat.add_le_add (MeasuredGroupedCutMask.maskBudget_mono dimension)
    (MeasuredPairedOutputCodec.budget_mono dimension)) 4

theorem payloadDrawBudget_mono {n m d D w W : Nat} (dimension : n ≤ m) (payload : d ≤ D) (counters : w ≤ W) :
    payloadDrawBudget n d w ≤ payloadDrawBudget m D W :=
  Nat.add_le_add (MeasuredGroupedDrawFrame.budget_mono dimension counters)
    (MeasuredGroupedDrawFrame.cutPayloadBudget_mono payload counters)

end DirectedFlowCutGap.MeasuredGroupedSerializedWire
