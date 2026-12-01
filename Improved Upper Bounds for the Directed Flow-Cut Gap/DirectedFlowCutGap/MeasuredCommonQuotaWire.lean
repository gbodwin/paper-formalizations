import DirectedFlowCutGap.MeasuredCommonQuotaPreparation
import DirectedFlowCutGap.MeasuredFamilySampler
import DirectedFlowCutGap.RationalGuardedLargeBudgetEdgeWire

/-! The measured original graph entry for the common-arc quota family.
All reached preparation and sampling fees survive guard or tape refusal. -/
namespace DirectedFlowCutGap.MeasuredCommonQuotaWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw cutOutput)
open MeasuredRescaleWire (unpack unpackPaid unpackPaid_value unpackPaid_paid)

def specification (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) :=
  (unpack source).bind fun ⟨n,A,w⟩ =>
    (RationalMandatoryQuotaFamily.select A w).map fun family =>
      ⟨n, EncodedSolverBits.run (BinaryFamilySampler.choose family trials) tape⟩

def draw (source : Bits) (trials : ℕ) (tape : Bits) : Option (Σ n, Draw n) × ℕ :=
  let parsed := unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2)
  | some ⟨n,A,w⟩ =>
    let prepared := MeasuredCommonQuotaPreparation.prepare A w
    match prepared.1 with
    | none => (none,parsed.2+prepared.2)
    | some family =>
      let selected := MeasuredFamilySampler.draw family trials tape
      (some ⟨n,selected.1⟩,parsed.2+prepared.2+selected.2)

def budget (n width trials : ℕ) : ℕ :=
  MeasuredRescaleWire.unpackBudget n width + MeasuredCommonQuotaPreparation.budget n (width+1) +
    BinaryFamilySampler.budget (2*n) trials + BinaryFamilySampler.listCharge (2*n)

theorem draw_spec (source : Bits) (trials : ℕ) (tape : Bits) :
    (draw source trials tape).1 = specification source trials tape ∧
      (draw source trials tape).2 ≤ budget (((unpackPaid source).1.map Sigma.fst).getD 0) source.length trials := by
  have parseFee := unpackPaid_paid source
  unfold draw specification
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
    have decoded : unpack source = some ⟨n,(A,w)⟩ := (unpackPaid_value source).symm.trans found
    obtain ⟨dimension,rawFits⟩ := MeasuredRescaleWire.unpack_fields decoded
    have counterFit : n.size ≤ source.length+1 := by
      have dim : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    have prep := MeasuredCommonQuotaPreparation.prepare_spec A w (Nat.succ_pos _) counterFit
      (fun e => BinaryFractionalWalkBounds.stored_mono (rawFits e.1 e.2) (Nat.le_succ _))
    have prepFee : (MeasuredCommonQuotaPreparation.prepare A w).2 ≤
        MeasuredCommonQuotaPreparation.budget n (source.length+1) := prep.2
    rw [found] at parseFee
    change (unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget n source.length at parseFee
    simp only [Option.bind_some, Option.map_some, Option.getD_some]
    rw [prep.1]
    cases chosen : RationalMandatoryQuotaFamily.select A w with
    | none =>
      refine ⟨rfl,?_⟩
      change (unpackPaid source).2+(MeasuredCommonQuotaPreparation.prepare A w).2 ≤ budget n source.length trials
      unfold budget
      omega
    | some family =>
      refine ⟨?_,?_⟩
      · simp only [MeasuredFamilySampler.draw_eq]
        rfl
      · have paid := MeasuredFamilySampler.draw_paid family trials tape
        have horizon := (RationalMandatoryQuotaFamily.select_spec A w chosen).2.1
        have capped : BinaryFamilySampler.budget family.length trials+BinaryFamilySampler.listCharge family.length ≤
            BinaryFamilySampler.budget (2*n) trials+BinaryFamilySampler.listCharge (2*n) := by
          unfold BinaryFamilySampler.budget BinaryFamilySampler.listCharge
          gcongr
        change (unpackPaid source).2+(MeasuredCommonQuotaPreparation.prepare A w).2+
          (MeasuredFamilySampler.draw family trials tape).2 ≤ budget n source.length trials
        unfold budget
        omega

theorem draw_used {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : unpack source = some ⟨n,(A,w)⟩) {family : List (Finset (Edge n))}
    (chosen : RationalMandatoryQuotaFamily.select A w = some family) (trials : ℕ) (tape : Bits)
    (enough : trials*FairBitWords.width family.length ≤ tape.length) :
    ∃ cut paid used, (draw source trials tape).1 = some ⟨n,some ((cut,paid),(tape.drop used,used))⟩ ∧
      used ≤ trials*FairBitWords.width family.length := by
  obtain ⟨cut,paid,used,result,bound⟩ := BinaryFamilySampler.choose_used family trials tape enough
  refine ⟨cut,paid,used,?_,bound⟩
  rw [(draw_spec source trials tape).1]
  simp [specification,decoded,chosen,result]

theorem draw_valid {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : unpack source = some ⟨n,(A,w)⟩) {family : List (Finset (Edge n))}
    (chosen : RationalMandatoryQuotaFamily.select A w = some family) {trials paid used : ℕ}
    {tape suffix : Bits} {cut : Finset (Edge n)}
    (found : (draw source trials tape).1 = some ⟨n,some ((some cut,paid),(suffix,used))⟩) :
    Good A w cut := by
  rw [(draw_spec source trials tape).1] at found
  have result : EncodedSolverBits.run (BinaryFamilySampler.choose family trials) tape =
      some ((some cut,paid),(suffix,used)) := by
    simpa [specification,decoded,chosen] using found
  have seen := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary family trials) result
  exact (RationalMandatoryQuotaFamily.select_spec A w chosen).2.2.1 cut
    ((BinaryFamilySampler.choose_supported family trials seen).1 cut (by simp))

theorem draw_law {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : unpack source = some ⟨n,(A,w)⟩) {family : List (Finset (Edge n))}
    (chosen : RationalMandatoryQuotaFamily.select A w = some family) (trials : ℕ) :
    let q := trials*FairBitWords.width family.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape).1)
    p none = BoundedBitRejection.law family.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        4*(originalWeight A w e : ℝ)*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let q := trials*FairBitWords.width family.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => cutOutput n (draw source trials tape).1)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have law := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × ℕ) => (o.map Prod.fst).join))
    (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within family trials)
      (BinaryFamilySampler.choose_binary family trials))
  have observation (tape : Bits) : (draw source trials tape).1 = specification source trials tape :=
    (draw_spec source trials tape).1
  have same : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose family trials)).map Prod.fst := by
    simpa [p,q,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,
      observation,specification,decoded,chosen,cutOutput] using law
  rw [same]
  have spec := RationalMandatoryQuotaFamily.select_spec A w chosen
  refine ⟨BinaryFamilySampler.choose_failure family spec.1 trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal family spec.1 trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (family.countP (fun X => decide (e ∈ X)) : ℝ)/(family.length : ℝ) :=
    by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans (spec.2.2.2 e)

end DirectedFlowCutGap.MeasuredCommonQuotaWire
