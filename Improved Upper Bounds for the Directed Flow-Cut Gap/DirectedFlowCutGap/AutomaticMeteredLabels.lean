import DirectedFlowCutGap.AutomaticWeakLabels
import DirectedFlowCutGap.MeteredLabelledDraw
import DirectedFlowCutGap.MeasuredRescaleWire

/-! Derive the checked label input from the original graph and reuse the
existing metered draw. -/
namespace DirectedFlowCutGap.AutomaticMeteredLabels

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open BinaryRational (StoredBounded)
open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value unpackPaid_paid)

def labels {n : Nat} (A : Adjacency n) (i : Fin n) : Fin n :=
  (AutomaticWeakLabels.derive A).1[i.val]

def typedDraw {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits) :
    Option (Draw n) × Nat :=
  let grouping := AutomaticWeakLabels.derive A
  let result := MeteredLabelledDraw.draw A w (fun i => grouping.1[i.val]) trials tape
  (result.1,grouping.2+result.2+4)

def typedBudget (n width trials : Nat) : Nat :=
  AutomaticWeakLabels.budget n+MeteredLabelledDraw.budget n n width trials+4

theorem typed_spec {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (typedDraw A w trials tape).1 = LabelledSurplusDraw.draw A w (labels A) trials tape ∧
      (typedDraw A w trials tape).2 ≤ typedBudget n width trials := by
  have proved := MeteredLabelledDraw.draw_spec A w (labels A) trials tape positive size fits
  refine ⟨proved.1,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (AutomaticWeakLabels.derive_paid A) proved.2) 4

def reference (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) :=
  (unpack source).bind fun ⟨n,A,w⟩ =>
    (LabelledSurplusDraw.draw A w (labels A) trials tape).map (fun result => ⟨n,result⟩)

def draw (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) × Nat :=
  let input := unpackPaid source
  match input.1 with
  | none => (none,input.2+3)
  | some ⟨n,A,w⟩ =>
    let result := typedDraw A w trials tape
    (result.1.map (fun cut => ⟨n,cut⟩),input.2+result.2+4)

def budget (n width trials : Nat) : Nat := MeasuredRescaleWire.unpackBudget n width+typedBudget n (width+1) trials+4

theorem draw_spec (source : Bits) (trials : Nat) (tape : Bits) :
    (draw source trials tape).1 = reference source trials tape ∧
      (draw source trials tape).2 ≤ budget (((unpackPaid source).1.map Sigma.fst).getD 0) source.length trials := by
  have graphFee := unpackPaid_paid source
  unfold draw reference
  rw [← unpackPaid_value]
  dsimp only
  cases graph : (unpackPaid source).1 with
  | none =>
    have pay : (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
      simpa only [graph,Option.map_none,Option.getD_none] using graphFee
    refine ⟨rfl,?_⟩
    change (unpackPaid source).2+3 ≤ budget 0 source.length trials
    unfold budget
    omega
  | some packet =>
    obtain ⟨n,A,w⟩ := packet
    have graphDecoded : unpack source = some ⟨n,(A,w)⟩ := by
      rw [← unpackPaid_value]
      exact graph
    obtain ⟨dimension,fit⟩ := MeasuredRescaleWire.unpack_fields graphDecoded
    have size : n.size ≤ source.length+1 := by
      have bound : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    obtain ⟨same,paid⟩ := typed_spec A w trials tape (Nat.succ_pos _) size
      (fun e => BinaryFractionalWalkBounds.stored_mono (fit e.1 e.2) (Nat.le_succ _))
    have pay : (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget n source.length := by
      simpa only [graph,Option.map_some,Option.getD_some] using graphFee
    refine ⟨?_,?_⟩
    · change ((typedDraw A w trials tape).1.map fun cut => (⟨n,cut⟩ : Σ j, Draw j)) = _
      rw [same]
      rfl
    · change (unpackPaid source).2+(typedDraw A w trials tape).2+4 ≤ budget n source.length trials
      have next : (typedDraw A w trials tape).2 ≤ typedBudget n (source.length+1) trials := paid
      unfold budget
      omega

end DirectedFlowCutGap.AutomaticMeteredLabels
