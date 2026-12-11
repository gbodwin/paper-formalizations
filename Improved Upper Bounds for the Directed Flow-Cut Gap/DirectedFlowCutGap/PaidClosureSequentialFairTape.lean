import DirectedFlowCutGap.MeasuredPaidClosureSequentialDraw

/-! The optional paid-first sequential dispatcher has the same global
fair-tape guarantee as the reference, and coefficient two on approval. -/
namespace DirectedFlowCutGap.PaidClosureSequentialFairTape

open scoped ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower)
open RationalLooplessResidualSingleton (cut singleton_marginal)
open StoredCorridorCutMask (toCut)
open ExactFlowCutGap (efg)
open FiniteAmplification (probability probability_eq_sum)
open AddressedResidualDefaultTapeBudget (tapeBudget)
open AddressedResidualDefaultReadback (decode)
open MeasuredPaidClosureSequentialDraw (draw draw_accepted draw_refused)

private def Approved {n : Nat} (A : Adjacency n) (w : Weights n) : Prop :=
  ∃ X ⊆ cut A w (certifiedLower A w), Good A w X

theorem draw_enough {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (enough : tapeBudget source.length ≤ tape.length) :
    ∃ output X mask used, (draw source tape).1 = some ⟨n,some output⟩ ∧
      MeasuredCorridorMaskOutput.read n output.bits = some mask ∧ toCut mask = X ∧ Good A w X ∧
      output.remaining = (tape.drop used,used) ∧ used ≤ tapeBudget source.length := by
  classical
  by_cases approved : Approved A w
  · obtain ⟨mask,fee,found,read,value,good,_⟩ := draw_accepted (tape := tape) decoded approved
    exact ⟨⟨mask.toList,false,fee,(tape,0)⟩,cut A w (certifiedLower A w),mask,0,found,read,
      value,value ▸ good,rfl,Nat.zero_le _⟩
  · rw [draw_refused decoded approved]
    obtain ⟨output,X,mask,used,found,read,value,good,suffix,bound,_⟩ :=
      GuardedAlignedDefaultDraw.drawBits_enough decoded enough
    exact ⟨output,X,mask,used,found,read,value,good,suffix,bound⟩

noncomputable def literalLaw (n : Nat) (source : Bits) : PMF (Option (Finset (Edge n))) :=
  (EncodedSolverBits.fairTape (tapeBudget source.length)).map fun tape => decode n (draw source tape).1

private theorem decode_approved {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (approved : Approved A w) :
    decode n (draw source tape).1 = some (cut A w (certifiedLower A w)) := by
  obtain ⟨mask,_,found,read,value,_,_⟩ := draw_accepted (tape := tape) decoded approved
  simp only [decode,found,ite_true,Option.bind_some,read,Option.map_some,value]

theorem literalLaw_approved {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (approved : ∃ X ⊆ cut A w (certifiedLower A w), Good A w X) :
    literalLaw n source = PMF.pure (some (cut A w (certifiedLower A w))) := by
  unfold literalLaw
  simp only [decode_approved decoded approved]
  exact PMF.map_const _ _

theorem literalLaw_refused {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (refused : ¬ ∃ X ⊆ cut A w (certifiedLower A w), Good A w X) :
    literalLaw n source = GuardedAlignedDefaultDraw.literalLaw n source := by
  simp only [literalLaw,GuardedAlignedDefaultDraw.literalLaw,draw_refused decoded refused]

private theorem pure_event {n : Nat} (X : Finset (Edge n)) (e : Edge n) :
    probability (PMF.pure (some X)) (fun out => out.elim False (fun Y => e ∈ Y)) =
      if e ∈ X then (1 : ℝ) else 0 := by
  classical
  rw [probability_eq_sum,Finset.sum_eq_single (some X)]
  · simp
  · intro outcome _ unequal
    simp [PMF.pure_apply,unequal]
  · simp

theorem literalLaw_approved_marginal {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (approved : ∃ X ⊆ cut A w (certifiedLower A w), Good A w X) (e : Edge n) :
    probability (literalLaw n source) (fun out => out.elim False (fun X => e ∈ X)) ≤
      2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨mask,_,_,_,value,_,marginal⟩ := draw_accepted (tape := []) decoded approved
  rw [literalLaw_approved decoded approved,pure_event]
  simpa only [value] using marginal e

theorem literalLaw_spec {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    let p := literalLaw n source
    p none = 0 ∧ (∀ X, some X ∈ p.support → Good A w X) ∧
      ∀ e, probability p (fun out => out.elim False (fun X => e ∈ X)) ≤
        16*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  classical
  change literalLaw n source none = 0 ∧ _ ∧ _
  by_cases approved : Approved A w
  · rw [literalLaw_approved decoded approved]
    obtain ⟨mask,_,_,_,value,valid,marginal⟩ := draw_accepted (tape := []) decoded approved
    rw [value] at valid marginal
    refine ⟨by simp [PMF.pure_apply],?_,?_⟩
    · intro X support
      have eq : X = cut A w (certifiedLower A w) := by simpa only [PMF.support_pure,Set.mem_singleton_iff,Option.some.injEq] using support
      exact eq.symm ▸ valid
    · intro e
      rw [pure_event]
      exact (marginal e).trans (by gcongr; norm_num)
  · rw [literalLaw_refused decoded approved]
    exact GuardedAlignedDefaultDraw.literalLaw_spec decoded

end DirectedFlowCutGap.PaidClosureSequentialFairTape
