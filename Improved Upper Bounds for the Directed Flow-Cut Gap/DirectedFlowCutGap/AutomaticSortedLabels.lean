import DirectedFlowCutGap.AutomaticMeteredLabels
import DirectedFlowCutGap.MeteredSortedLabelledDraw
import DirectedFlowCutGap.MeasuredRescaleWire

/-! Derive the checked label input from the original graph and reuse the
measured sorted draw. -/
namespace DirectedFlowCutGap.AutomaticSortedLabels

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open BinaryRational (StoredBounded)
open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value unpackPaid_paid)

open AutomaticMeteredLabels (labels)

def typedDraw {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    {width : Nat} (one : 1 ≤ width) (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    Option (Draw n) × Nat :=
  let grouping := AutomaticWeakLabels.derive A
  let result := MeteredSortedLabelledDraw.run A w (fun i => grouping.1[i.val]) trials tape one fits
  (result.1,grouping.2+result.2+4)

def typedBudget (n width trials : Nat) : Nat :=
  AutomaticWeakLabels.budget n+MeteredSortedLabelledDraw.budget n n width trials+4

theorem typed_spec {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (typedDraw A w trials tape positive fits).1 = LocalSpanDraw.drawSorted A w (labels A) trials tape ∧
      (typedDraw A w trials tape positive fits).2 ≤ typedBudget n width trials := by
  have proved := MeteredSortedLabelledDraw.run_spec A w (labels A) trials tape le_rfl positive size fits
  refine ⟨proved.1,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (AutomaticWeakLabels.derive_paid A) proved.2) 4

def reference (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (unpack source).bind fun ⟨n,A,w⟩ =>
    (LocalSpanDraw.drawSorted A w (labels A) trials tape).map (fun result => ⟨n,result⟩)

private def drawParsed (source : Bits) (trials : Nat) (tape : Bits) :
    (parsed : Option (Σ n, Adjacency n × Weights n)) →
    (unpackPaid source).1 = parsed → Option (Σ n, Draw n) × Nat
  | none, _ => (none,(unpackPaid source).2+3)
  | some ⟨n,A,w⟩, decoded =>
    have graph : unpack source = some ⟨n,(A,w)⟩ := (unpackPaid_value source).symm.trans decoded
    have fields := (MeasuredRescaleWire.unpack_fields graph).2
    let result := typedDraw A w trials tape (Nat.succ_pos source.length)
      (fun e => BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _))
    (result.1.map (fun cut => ⟨n,cut⟩),(unpackPaid source).2+result.2+4)

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) × Nat :=
  drawParsed source trials tape (unpackPaid source).1 rfl

private theorem draw_parsed (source : Bits) (trials : Nat) (tape : Bits)
    (parsed : Option (Σ n, Adjacency n × Weights n)) (parseEq : (unpackPaid source).1 = parsed) :
    draw source trials tape = drawParsed source trials tape parsed parseEq := by
  subst parsed
  rfl

def budget (n width trials : Nat) : Nat := MeasuredRescaleWire.unpackBudget n width+typedBudget n (width+1) trials+4

theorem draw_spec (source : Bits) (trials : Nat) (tape : Bits) :
    (draw source trials tape).1 = reference source trials tape ∧
      (draw source trials tape).2 ≤ budget (((unpackPaid source).1.map Sigma.fst).getD 0) source.length trials := by
  have graphFee := unpackPaid_paid source
  cases graph : (unpackPaid source).1 with
  | none =>
    have parsed : unpack source = none := (unpackPaid_value source).symm.trans graph
    rw [draw_parsed source trials tape none graph]
    simp only [drawParsed, reference, parsed, Option.bind_none, Option.map_none, Option.getD_none]
    have pay : (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
      simpa only [graph,Option.map_none,Option.getD_none] using graphFee
    refine ⟨trivial,?_⟩
    unfold budget
    omega
  | some packet =>
    obtain ⟨n,A,w⟩ := packet
    have graphDecoded : unpack source = some ⟨n,(A,w)⟩ := by
      rw [← unpackPaid_value]
      exact graph
    rw [draw_parsed source trials tape _ graph]
    simp only [drawParsed, reference, graphDecoded, Option.bind_some, Option.map_some, Option.getD_some]
    obtain ⟨dimension,fit⟩ := MeasuredRescaleWire.unpack_fields graphDecoded
    have size : n.size ≤ source.length+1 := by
      have bound : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    have fits (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
      BinaryFractionalWalkBounds.stored_mono (fit e.1 e.2) (Nat.le_succ _)
    obtain ⟨same,paid⟩ := typed_spec A w trials tape (Nat.succ_pos _) size fits
    have pay : (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget n source.length := by
      simpa only [graph,Option.map_some,Option.getD_some] using graphFee
    refine ⟨?_,?_⟩
    · change ((typedDraw A w trials tape (Nat.succ_pos _) fits).1.map fun cut => (⟨n,cut⟩ : Σ j, Draw j)) = _
      rw [same]
    · change (unpackPaid source).2+(typedDraw A w trials tape (Nat.succ_pos _) fits).2+4 ≤ budget n source.length trials
      have next : (typedDraw A w trials tape (Nat.succ_pos _) fits).2 ≤ typedBudget n (source.length+1) trials := paid
      unfold budget
      omega

def typedDrawChecked {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) : Option (Draw n) × Nat :=
  let grouping := AutomaticWeakLabels.derive A
  let result := MeteredSortedLabelledDraw.runChecked A w (fun i => grouping.1[i.val]) trials tape fits
  (result.1, grouping.2+result.2+4)

def typedBudgetChecked (n width trials : Nat) : Nat :=
  AutomaticWeakLabels.budget n+MeteredSortedLabelledDraw.budgetChecked n n width trials+4

theorem typed_spec_checked {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (typedDrawChecked A w trials tape fits).1 = LocalSpanDraw.drawSorted A w (labels A) trials tape ∧
      (typedDrawChecked A w trials tape fits).2 ≤ typedBudgetChecked n width trials := by
  have proved := MeteredSortedLabelledDraw.run_checked_spec A w (labels A) trials tape
    le_rfl positive size fits
  exact ⟨proved.1, Nat.add_le_add_right (Nat.add_le_add (AutomaticWeakLabels.derive_paid A) proved.2) 4⟩

end DirectedFlowCutGap.AutomaticSortedLabels
