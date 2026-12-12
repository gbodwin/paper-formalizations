import DirectedFlowCutGap.RealWidthFamily

/-! Use d*n as a size parameter. No knowledge of the original factor,
an optimal short list or a width decomposition is needed to run the search. -/
namespace DirectedFlowCutGap.WidthShortSearch
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortFamilyOriginalFactor (factor)
open ShortListPrices (freq)
open ShortListPlay (rounds)
open ShortFamilyBenchmark (target)
open ShortFamilySearch (run)
open ShortListTrial (ban)
open LocalReachWidth (Width)
open ForbiddenReach (keep)
open MeasuredRescaleWire (unpack)
variable {n : ℕ}

def probe (A : Adjacency n) (w : Weights n) (T a : ℕ) :=
  decide ((ReducedForbiddenMass.support A w T a).card ≤ T)

theorem width_probe {A : Adjacency n} {w : Weights n} {d a : ℕ} (two : 2 ≤ d)
    (thin : Width (keep (graph A) (ban (target A w a) (d*n))) d) :
    probe A w (d*n) a = true :=
  decide_eq_true (LocalReachWidth.bound thin two)

theorem level {A : Adjacency n} {w : Weights n} {T : ℕ} (size : n ≤ T) (pos : 0 < T)
    (test : probe A w T (2*factor A w) = true) : (run A w T).level ≤ 2*factor A w := by
  have few : (ReducedForbiddenMass.support A w T (2*factor A w)).card ≤ T :=
    of_decide_eq_true test
  have small := ReducedForbiddenMass.small_of_card pos few
  by_contra! big
  have h := ReducedForbiddenMass.lower size pos big
  rw [div_lt_iff₀ (by positivity)] at h
  have cap := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℚ≥0) (factor A w))
  push_cast at h
  apply h.not_ge
  rw [mul_add,mul_one,two_mul (factor A w : ℚ≥0)]
  exact add_le_add le_rfl (cap.trans_eq (mul_one _))

theorem original (A : Adjacency n) (w : Weights n) {T : ℕ} (size : n ≤ T) (pos : 0 < T)
    (test : probe A w T (2*factor A w) = true) :
    let z := run A w T
    z.calls ≤ n.size ∧ 0 < z.value.length ∧ z.value.length ≤ rounds T ∧
    (∀ X ∈ z.value, Good A w X) ∧
    ∀ e, freq z.value e ≤ 8*(factor A w : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨_,⟨nonempty,short,good,law⟩,calls⟩ := ShortFamilySearch.guaranteed A w size pos
  refine ⟨calls,nonempty,short,good,fun e => (law e).trans ?_⟩
  have upper : ((run A w T).level : ℝ) ≤ 2*(factor A w : ℝ) := by
    exact_mod_cast level size pos test
  rw [target,NNRat.cast_mul,NNRat.cast_natCast,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (NNRat.cast_nonneg _)

theorem joint (pos : 0 < n) {A : Adjacency n} {w : Weights n}
    (thin : Width (keep (graph A) (ban (target A w (2*factor A w)) (2*n))) 2) :
    JointShortList.Law A w (8*(factor A w : ℝ)) :=
  JointShortList.original_of_level pos (level (by omega) (by omega) (width_probe le_rfl thin))

theorem fair {source : BinaryArithmetic.Bits} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,A,w⟩)
    (thin : Width (keep (graph A) (ban (target A w (2*factor A w)) (2*n))) 2)
    (e : Edge n) :
    BinaryJointDraw.deletion source e ≤ 16*(factor A w : ℝ)*(originalWeight A w e : ℝ) := by
  simp only [BinaryJointDraw.deletion,BinaryJointDraw.draw_eq]
  exact JointShortDraw.transfer parsed (joint e.1.pos thin) e

end DirectedFlowCutGap.WidthShortSearch
