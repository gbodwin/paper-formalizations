import DirectedFlowCutGap.ForbiddenCrossings

/-! Apply reachability reduction only to the predecessor of the reported
level. Reuse the original joint list, comparison and pricing calls. -/
namespace DirectedFlowCutGap.ReducedPriceCertificate
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortFamilyOriginalFactor (factor)
open ShortListTrial (ban)
open ShortFamilyBenchmark (target)
open ShortFamilySearch (run)
open JointShortList (Law Valid)
open ReducedForbiddenMass (scaled support overhead small_of_card)
open ForbiddenCrossings (crossing classes Returns sparse)
open MeasuredRescaleWire (unpack)
variable {n : ℕ}

def predecessor (A : Adjacency n) (w : Weights n) := (run A w (2*n)).level - 1
def banned (A : Adjacency n) (w : Weights n) := ban (target A w (predecessor A w)) (2*n)

def inspect (A : Adjacency n) (w : Weights n) : JointPriceReport.Report n :=
  let r := JointPriceReport.inspect A w
  let h := 1 + ⌈scaled A w (2*n) (r.level-1)⌉₊
  {r with multiplier := h, accepted := r.accepted || decide (h ≤ 2)}

theorem bound (pos : 0 < n) (A : Adjacency n) (w : Weights n) :
    Law A w (4*((inspect A w).multiplier : ℝ)*(factor A w : ℝ)) := by
  apply (JointShortList.both pos A w).2.2.mono
  rw [mul_assoc]
  have le : (run A w (2*n)).level ≤ (inspect A w).multiplier * factor A w :=
    ReducedForbiddenMass.level A w (T:=2*n) (by omega) (by omega)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)

theorem improvement (A : Adjacency n) (w : Weights n) :
    (inspect A w).cuts = JointShortList.run A w ∧
    (inspect A w).multiplier ≤ (JointPriceReport.inspect A w).multiplier ∧
    ((JointPriceReport.inspect A w).accepted = true → (inspect A w).accepted = true) := by
  refine ⟨rfl,ReducedForbiddenMass.improves A w (2*n),?_⟩
  intro yes
  simp only [inspect,yes,Bool.true_or]

theorem accepts (A : Adjacency n) (w : Weights n)
    (small : (inspect A w).multiplier ≤ 2) : (inspect A w).accepted = true := by
  change ((JointPriceReport.inspect A w).accepted || decide ((inspect A w).multiplier ≤ 2)) = true
  simp [small]

theorem sound (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (yes : (inspect A w).accepted = true) : Law A w (8*(factor A w : ℝ)) := by
  change ((JointPriceReport.inspect A w).accepted || decide ((inspect A w).multiplier ≤ 2)) = true at yes
  rw [Bool.or_eq_true] at yes
  rcases yes with previous | improved
  · exact JointPriceCertificate.sound pos previous
  · have small : (inspect A w).multiplier ≤ 2 := of_decide_eq_true improved
    have le : ((inspect A w).multiplier : ℝ) ≤ 2 := by exact_mod_cast small
    apply (bound pos A w).mono
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem of_size (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (few : (ForbiddenReduction.reduce A (banned A w)).card ≤ 2*n) :
    (inspect A w).accepted = true := by
  have small : scaled A w (2*n) (predecessor A w) ≤ 1 :=
    small_of_card (by omega) few
  have rounded := Nat.ceil_mono small
  rw [Nat.ceil_one] at rounded
  apply accepts
  exact Nat.add_le_add_left rounded 1

theorem of_crossings (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (few : (crossing A (banned A w)).card ≤ 2 * classes A (banned A w)) :
    (inspect A w).accepted = true := of_size pos (sparse few)

theorem of_returns (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (back : Returns A (banned A w)) : (inspect A w).accepted = true :=
  of_size pos (ForbiddenCrossings.of_returns back)

theorem fair {source : BinaryArithmetic.Bits} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,A,w⟩) (yes : (inspect A w).accepted = true) (e : Edge n) :
    BinaryJointDraw.deletion source e ≤ 16*(factor A w : ℝ)*(originalWeight A w e : ℝ) := by
  simp only [BinaryJointDraw.deletion,BinaryJointDraw.draw_eq]
  exact JointShortDraw.transfer parsed (sound e.1.pos yes) e

end DirectedFlowCutGap.ReducedPriceCertificate
