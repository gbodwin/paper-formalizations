import DirectedFlowCutGap.MeasuredFamilySampler
import DirectedFlowCutGap.MeasuredUnitBudgetWire

/-! The original unit-budget entry joins measured preparation and literal
sampling in one work count. A truncated tape retains the reached sampler
fee in addition to the preparation fee. -/
namespace DirectedFlowCutGap.MeasuredUnitBudgetTotalWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal)
open RationalGuardedLargeBudgetEdgeWire (Draw)

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) × ℕ :=
  let prepared := MeasuredUnitBudgetWire.prepare source
  match prepared.1 with
  | none => (none,prepared.2)
  | some ⟨n,family⟩ =>
    let selected := MeasuredFamilySampler.draw family trials tape
    (some ⟨n,selected.1⟩,prepared.2 + selected.2)

private def dimension (source : Bits) : ℕ :=
  ((ChargedSourceAssembly.edge source).1.map Sigma.fst).getD 0

private theorem unpack_dimension {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩) : dimension source = n := by
  unfold MeasuredRescaleWire.unpack MeasuredRescaleWire.parse at decoded
  rw [← ChargedSourceAssembly.edge_value] at decoded
  unfold dimension
  cases scanned : (ChargedSourceAssembly.edge source).1 with
  | none => simp [scanned] at decoded
  | some frame =>
    obtain ⟨m,D⟩ := frame
    rw [scanned] at decoded
    by_cases empty : D.demands.isEmpty = true
    · simp only [Option.filter_some,empty,ite_true,Option.map_some] at decoded
      exact congrArg Sigma.fst (Option.some.inj decoded)
    · simp [Option.filter_some,empty] at decoded

private theorem prepared_horizon {source : Bits} {n : ℕ} {family : List (Finset (Edge n))}
    (prepared : (MeasuredUnitBudgetWire.prepare source).1 = some ⟨n,family⟩) :
    family.length ≤ 2*n ∧ dimension source = n := by
  rw [(MeasuredUnitBudgetWire.prepare_spec source).1] at prepared
  cases decoded : MeasuredRescaleWire.unpack source with
  | none => simp [decoded] at prepared
  | some frame =>
    obtain ⟨m,A,w⟩ := frame
    by_cases good : 0 < m ∧ originalTotal A w = 1
    · simp only [decoded,Option.bind_some,ite_eq_left good] at prepared
      have same := Option.some.inj prepared
      have vertices : m = n := congrArg Sigma.fst same
      subst n
      have chosen : RationalUnitBudgetEdgeFamily.cuts A w = family := by
        simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using same
      subst family
      exact ⟨(RationalUnitBudgetEdgeFamily.cuts_spec good.1 A w good.2).2.1,unpack_dimension decoded⟩
    · simp [decoded,good] at prepared

def budget (n width trials : ℕ) : ℕ :=
  MeasuredUnitBudgetWire.budget n width + BinaryFamilySampler.budget (2*n) trials +
    BinaryFamilySampler.listCharge (2*n)

theorem draw_spec (source : Bits) (trials : ℕ) (tape : Bits) :
    (draw source trials tape).1 = (MeasuredUnitBudgetWire.draw source trials tape).1 ∧
      (draw source trials tape).2 ≤ budget
        (((ChargedSourceAssembly.edge source).1.map Sigma.fst).getD 0) source.length trials := by
  have prep := (MeasuredUnitBudgetWire.prepare_spec source).2
  change (MeasuredUnitBudgetWire.prepare source).2 ≤ MeasuredUnitBudgetWire.budget (dimension source) source.length at prep
  change (draw source trials tape).1 = (MeasuredUnitBudgetWire.draw source trials tape).1 ∧
    (draw source trials tape).2 ≤ budget (dimension source) source.length trials
  unfold draw MeasuredUnitBudgetWire.draw
  dsimp only
  cases found : (MeasuredUnitBudgetWire.prepare source).1 with
  | none =>
    refine ⟨rfl,?_⟩
    change (MeasuredUnitBudgetWire.prepare source).2 ≤ budget (dimension source) source.length trials
    unfold budget
    omega
  | some packet =>
    obtain ⟨n,family⟩ := packet
    obtain ⟨horizon,sized⟩ := prepared_horizon found
    refine ⟨?_,?_⟩
    · simp only [MeasuredFamilySampler.draw_eq]
      rfl
    · have selected := MeasuredFamilySampler.draw_paid family trials tape
      have bounded : BinaryFamilySampler.budget family.length trials + BinaryFamilySampler.listCharge family.length ≤
          BinaryFamilySampler.budget (2*n) trials + BinaryFamilySampler.listCharge (2*n) := by
        unfold BinaryFamilySampler.budget BinaryFamilySampler.listCharge
        gcongr
      rw [sized] at prep ⊢
      unfold budget
      change (MeasuredUnitBudgetWire.prepare source).2 + (MeasuredFamilySampler.draw family trials tape).2 ≤ _
      omega

end DirectedFlowCutGap.MeasuredUnitBudgetTotalWire
