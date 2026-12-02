import DirectedFlowCutGap.BinaryLabelRows
import DirectedFlowCutGap.MeteredLabelledDraw
import DirectedFlowCutGap.MeasuredRescaleWire

/-! Combine the existing original threshold graph bitstring with a separate
list of binary label words. Label indices and row count are checked before sampling. -/
namespace DirectedFlowCutGap.LabelledSurplusWire

open BinaryArithmetic (Bits)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value unpackPaid_paid)

private def asVector {A : Type} (n : Nat) (rows : List A) : Option (Vector A n) :=
  if count : rows.length = n then
    some ⟨rows.toArray, by simpa only [List.size_toArray] using count⟩
  else none

def labelWidth (k : Nat) (words : List Bits) : Nat :=
  words.foldr (fun word width => max word.length width) k.size

private theorem label_width (k : Nat) (words : List Bits) :
    k.size ≤ labelWidth k words ∧ ∀ word ∈ words, word.length ≤ labelWidth k words := by
  induction words with
  | nil => simp [labelWidth]
  | cons word rest ih =>
    change k.size ≤ max word.length (labelWidth k rest) ∧ _
    refine ⟨ih.1.trans (le_max_right ..), ?_⟩
    intro item found
    rcases List.mem_cons.mp found with rfl | later
    · exact le_max_left ..
    · exact (ih.2 item later).trans (le_max_right ..)

def reference (source : Bits) (k : Nat) (words : List Bits) (trials : Nat) (tape : Bits) :
    Option (Σ n, Draw n) :=
  (unpack source).bind fun ⟨n,A,w⟩ =>
    ((BinaryLabelRows.parse k words).bind (asVector n)).bind fun labels =>
      (LabelledSurplusDraw.draw A w (fun i => labels[i.val]) trials tape).map (fun result => ⟨n,result⟩)

def draw (source : Bits) (k : Nat) (words : List Bits) (trials : Nat) (tape : Bits) :
    Option (Σ n, Draw n) × Nat :=
  let graph := unpackPaid source
  match graph.1 with
  | none => (none,graph.2+3)
  | some ⟨n,A,w⟩ =>
    let rows := BinaryLabelRows.read k words
    let setup := graph.2+rows.2+12*(words.length+n+1)
    match rows.1.bind (asVector n) with
    | none => (none,setup+4)
    | some labels =>
      let result := MeteredLabelledDraw.draw A w (fun i => labels[i.val]) trials tape
      (result.1.map (fun cut => ⟨n,cut⟩),setup+result.2+4)

def budget (n k sourceWidth rows wordsWidth trials : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget n sourceWidth+BinaryLabelRows.budget rows wordsWidth+
    12*(rows+n+1)+4+MeteredLabelledDraw.budget n k (sourceWidth+1) trials

theorem draw_spec (source : Bits) (k : Nat) (words : List Bits) (trials : Nat) (tape : Bits) :
    (draw source k words trials tape).1 = reference source k words trials tape ∧
      (draw source k words trials tape).2 ≤
        budget (((unpackPaid source).1.map Sigma.fst).getD 0) k source.length words.length
          (labelWidth k words) trials := by
  have graphFee := unpackPaid_paid source
  have width := label_width k words
  have wordsRead := BinaryLabelRows.read_spec k words width.1 width.2
  unfold draw reference
  rw [← unpackPaid_value]
  dsimp only
  cases graph : (unpackPaid source).1 with
  | none =>
    have payGraph : (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
      simpa only [graph, Option.map_none, Option.getD_none] using graphFee
    refine ⟨rfl,?_⟩
    change (unpackPaid source).2+3 ≤ budget 0 k source.length words.length (labelWidth k words) trials
    unfold budget
    omega
  | some packet =>
    obtain ⟨n,A,w⟩ := packet
    have graphDecoded : unpack source = some ⟨n,(A,w)⟩ := by
      rw [← unpackPaid_value]
      exact graph
    obtain ⟨dimension, atMost⟩ := MeasuredRescaleWire.unpack_fields graphDecoded
    have size : n.size ≤ source.length+1 := by
      have bound : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    have payGraph : (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget n source.length := by
      simpa only [graph, Option.map_some, Option.getD_some] using graphFee
    have payWords := wordsRead.2
    simp only [Option.map_some, Option.getD_some]
    rw [wordsRead.1]
    simp only [Option.bind_some]
    cases certificate : (BinaryLabelRows.parse k words).bind (asVector n) with
    | none =>
      refine ⟨rfl,?_⟩
      change (unpackPaid source).2+(BinaryLabelRows.read k words).2+12*(words.length+n+1)+4 ≤
        budget n k source.length words.length (labelWidth k words) trials
      unfold budget
      omega
    | some labels =>
      let typed := MeteredLabelledDraw.draw A w (fun i => labels[i.val]) trials tape
      obtain ⟨same,fee⟩ := MeteredLabelledDraw.draw_spec A w (fun i => labels[i.val]) trials tape
        (Nat.succ_pos _) size (fun e => BinaryFractionalWalkBounds.stored_mono (atMost e.1 e.2) (Nat.le_succ _))
      refine ⟨?_,?_⟩
      · change (typed.1.map fun result => (⟨n,result⟩ : Σ p, Draw p)) =
          (LabelledSurplusDraw.draw A w (fun i => labels[i.val]) trials tape).map (fun result => ⟨n,result⟩)
        exact congrArg (Option.map (fun result => (⟨n,result⟩ : Σ p, Draw p))) same
      · change (unpackPaid source).2+(BinaryLabelRows.read k words).2+12*(words.length+n+1)+typed.2+4 ≤
          budget n k source.length words.length (labelWidth k words) trials
        change typed.2 ≤ MeteredLabelledDraw.budget n k (source.length+1) trials at fee
        unfold budget
        omega

private theorem asVector_toList {A : Type} {n : Nat} (rows : Vector A n) :
    asVector n rows.toList = some rows := by
  unfold asVector
  rw [dite_eq_left Vector.length_toList]
  apply congrArg some
  exact Vector.toArray_inj.mp Vector.toArray_toList

theorem draw_encode {n k : Nat} (A : BinaryFractionalWalkOracle.Adjacency n)
    (w : RationalEdgeThresholds.Weights n) (labels : Vector (Fin k) n)
    (trials : Nat) (tape : Bits) :
    (draw (MeasuredRescaleWire.encode A w) k (BinaryLabelRows.encode labels.toList) trials tape).1 =
      (LabelledSurplusDraw.draw A w (fun i => labels[i.val]) trials tape).map (fun result => ⟨n,result⟩) := by
  rw [(draw_spec _ _ _ _ _).1]
  simp only [reference, MeasuredRescaleWire.unpack_encode, BinaryLabelRows.parse_encode,
    asVector_toList, Option.bind_some]

end DirectedFlowCutGap.LabelledSurplusWire
