import DirectedFlowCutGap.RationalUpperFactorBuild
import DirectedFlowCutGap.EdgeFactorRefutation
import DirectedFlowCutGap.RationalDirectInstanceFactor

/-! Build independently checkable certificates for the computed least factor. -/
namespace DirectedFlowCutGap.RationalLeastFactorBuild

open scoped NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open CompactExactCutLaw (Edge)

structure Certificate (n : ℕ) where
  factor : ℕ
  upper : RationalUpperFactorBuild.Witness n
  lower : Option ((Edge n → ℚ) × EdgeFactorRefutation.Proof n)

def Certificate.check {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n) : Bool :=
  match cert.lower with
  | none => cert.upper.check A w cert.factor && decide (cert.factor = 0)
  | some (prices, tree) =>
      EdgeFactorRefutation.checkLeast A w cert.factor cert.upper.cut cert.upper.mass prices tree

private def assemble {n : ℕ} (A : Adjacency n) (w : Weights n) (k : ℕ)
    (upper : RationalUpperFactorBuild.Witness n) : Option (Certificate n) :=
  if k = 0 then some ⟨k,upper,none⟩
  else (EdgeFactorRefutation.buildFromFactor A w (k-1)).map (fun lower => ⟨k,upper,some lower⟩)

def build {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Certificate n) :=
  let k := RationalDirectInstanceFactor.evaluate A w
  (RationalUpperFactorBuild.build A w k).bind (assemble A w k)

theorem check_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (cert : Certificate n)
    (checked : cert.check A w = true) : cert.factor = RationalInstanceEdgeFactor.least A w := by
  unfold Certificate.check at checked
  cases lower : cert.lower with
  | none =>
    simp only [lower,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨upper,zero⟩ := checked
    have valid := RationalUpperFactorCertificate.check_sound A w cert.factor cert.upper.cut cert.upper.mass upper
    have atMost := RationalInstanceEdgeFactor.least_le_of_factor A w cert.factor valid
    omega
  | some pair =>
    obtain ⟨prices,tree⟩ := pair
    rw [lower] at checked
    exact (EdgeFactorRefutation.checkLeast_sound A w cert.factor cert.upper.cut cert.upper.mass prices tree checked).symm

theorem build_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {cert : Certificate n}
    (found : build A w = some cert) :
    cert.check A w = true ∧ cert.upper.size ≤ (RationalExactEdgeOracle.arcSet A).card+1 := by
  let k := RationalDirectInstanceFactor.evaluate A w
  change (RationalUpperFactorBuild.build A w k).bind (assemble A w k) = some cert at found
  cases upperEq : RationalUpperFactorBuild.build A w k with
  | none => simp [upperEq] at found
  | some upper =>
    have upperResult := RationalUpperFactorBuild.build_spec A w k upperEq
    rw [upperEq,Option.bind_some] at found
    by_cases zero : k = 0
    · have same : Certificate.mk k upper none = cert := by
        simpa only [assemble,zero,ite_true,Option.some.injEq] using found
      subst cert
      refine ⟨?_,upperResult.1⟩
      change (upper.check A w k && decide (k = 0)) = true
      rw [upperResult.2]
      simp [zero]
    · simp only [assemble,zero,ite_false] at found
      cases lowerEq : EdgeFactorRefutation.buildFromFactor A w (k-1) with
      | none => simp [lowerEq] at found
      | some lower =>
        have same : Certificate.mk k upper (some lower) = cert := by simpa [lowerEq] using found
        subst cert
        obtain ⟨prices,tree⟩ := lower
        have lowerCheck := EdgeFactorRefutation.buildFromFactor_checks A w (k-1) prices tree lowerEq
        change EdgeFactorRefutation.checkLeast A w k upper.cut upper.mass prices tree = true ∧ _
        exact ⟨by simp [EdgeFactorRefutation.checkLeast,
          show RationalUpperFactorCertificate.check A w k upper.cut upper.mass = true from upperResult.2,
          zero,lowerCheck],upperResult.1⟩

theorem build_total {n : ℕ} (A : Adjacency n) (w : Weights n) : ∃ cert, build A w = some cert := by
  let k := RationalDirectInstanceFactor.evaluate A w
  have equal : k = RationalInstanceEdgeFactor.least A w := RationalDirectInstanceFactor.evaluate_eq A w
  have valid : HasEdgeRoundingFactor (graph A) (weights w) (k : ℝ) :=
    equal.symm ▸ RationalInstanceEdgeFactor.least_valid A w
  cases result : RationalUpperFactorBuild.build A w k with
  | none => exact (((RationalUpperFactorBuild.build_none_iff A w k).mp result) valid).elim
  | some upper =>
    by_cases zero : k = 0
    · exact ⟨⟨k,upper,none⟩,by
        change (RationalUpperFactorBuild.build A w k).bind (assemble A w k) = _
        rw [result,Option.bind_some]
        simp [assemble,zero]⟩
    · have predecessor : ¬ HasEdgeRoundingFactor (graph A) (weights w) ((k-1 : ℕ) : ℝ) := by
        intro smaller
        have h := RationalInstanceEdgeFactor.least_le_of_factor A w (k-1) smaller
        omega
      cases lower : EdgeFactorRefutation.buildFromFactor A w (k-1) with
      | none => exact (predecessor ((EdgeFactorRefutation.buildFromFactor_none_iff A w (k-1)).mp lower)).elim
      | some witness => exact ⟨⟨k,upper,some witness⟩,by
        change (RationalUpperFactorBuild.build A w k).bind (assemble A w k) = _
        rw [result,Option.bind_some]
        simp [assemble,zero,lower]⟩

end DirectedFlowCutGap.RationalLeastFactorBuild
