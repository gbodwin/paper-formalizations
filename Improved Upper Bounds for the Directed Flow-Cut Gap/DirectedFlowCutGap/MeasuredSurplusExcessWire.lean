import DirectedFlowCutGap.MeasuredFamilySampler
import DirectedFlowCutGap.MeasuredSurplusExcessPreparation

/-! Account for the original-frame direct and refined surplus guards,
ordered quota preparation and the reached bounded draw. -/
namespace DirectedFlowCutGap.MeasuredSurplusExcessWire

open BinaryArithmetic (Bits)
open RationalEdgeDecomposition (originalTotal)
open NormalizedSurplusQuota (cuts)
open SurplusExcessWire (Accepted family_spec)
open RationalNearUnitEdgeFamily (mandatory)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open MeasuredRescaleWire (unpackPaid unpackPaid_value unpackPaid_paid)

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) × ℕ :=
  let read := unpackPaid source
  match read.1 with
  | none => (none,read.2)
  | some ⟨n,A,w⟩ =>
    let prepared := MeasuredSurplusExcessPreparation.prepare A w
    match prepared.1 with
    | none => (none,read.2+prepared.2)
    | some family =>
      let selected := MeasuredFamilySampler.draw family trials tape
      (some ⟨n,selected.1⟩,read.2+prepared.2+selected.2)

def budget (n width trials : ℕ) : ℕ :=
  MeasuredRescaleWire.unpackBudget n width+MeasuredSurplusExcessPreparation.budget n (width+1)+
    BinaryFamilySampler.budget (2*n) trials+BinaryFamilySampler.listCharge (2*n)

theorem draw_spec (source : Bits) (trials : ℕ) (tape : Bits) :
    (draw source trials tape).1 = SurplusExcessWire.draw source trials tape ∧
      (draw source trials tape).2 ≤ budget (((unpackPaid source).1.map Sigma.fst).getD 0) source.length trials := by
  have parseFee := unpackPaid_paid source
  unfold draw SurplusExcessWire.draw
  rw [← unpackPaid_value]
  dsimp only
  cases found : (unpackPaid source).1 with
  | none =>
    refine ⟨rfl,?_⟩
    change (unpackPaid source).2 ≤ budget 0 source.length trials
    rw [found] at parseFee
    change (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length at parseFee
    unfold budget
    omega
  | some packet =>
    obtain ⟨n,A,w⟩ := packet
    have exactGraph : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩ := by
      rw [← unpackPaid_value]
      exact found
    obtain ⟨dimension,rawFits⟩ := MeasuredRescaleWire.unpack_fields exactGraph
    have counterFit : n.size ≤ source.length+1 := by
      have dim : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    have prep := MeasuredSurplusExcessPreparation.prepare_spec A w (Nat.succ_pos _) counterFit
      (fun e => BinaryFractionalWalkBounds.stored_mono (rawFits e.1 e.2) (Nat.le_succ _))
    have prepFee : (MeasuredSurplusExcessPreparation.prepare A w).2 ≤
        MeasuredSurplusExcessPreparation.budget n (source.length+1) := prep.2
    rw [found] at parseFee
    change (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget n source.length at parseFee
    simp only [Option.bind_some,Option.map_some,Option.getD_some]
    by_cases admitted : Accepted A w
    · have prepared : (MeasuredSurplusExcessPreparation.prepare A w).1 = some (cuts A w) := prep.1.trans (ite_eq_left admitted)
      rw [prepared,ite_eq_left admitted]
      refine ⟨?_,?_⟩
      · simp only [MeasuredFamilySampler.draw_eq]
        rfl
      · have paid := MeasuredFamilySampler.draw_paid (cuts A w) trials tape
        have horizon := (family_spec A w admitted).2.1
        have capped : BinaryFamilySampler.budget (cuts A w).length trials+BinaryFamilySampler.listCharge (cuts A w).length ≤
            BinaryFamilySampler.budget (2*n) trials+BinaryFamilySampler.listCharge (2*n) := by
          unfold BinaryFamilySampler.budget BinaryFamilySampler.listCharge
          gcongr
        change (unpackPaid source).2+(MeasuredSurplusExcessPreparation.prepare A w).2+
          (MeasuredFamilySampler.draw (cuts A w) trials tape).2 ≤ budget n source.length trials
        unfold budget
        omega
    · have refused : (MeasuredSurplusExcessPreparation.prepare A w).1 = none := prep.1.trans (ite_eq_right admitted)
      rw [refused,ite_eq_right admitted]
      refine ⟨rfl,?_⟩
      change (unpackPaid source).2+(MeasuredSurplusExcessPreparation.prepare A w).2 ≤ budget n source.length trials
      unfold budget
      omega

end DirectedFlowCutGap.MeasuredSurplusExcessWire
