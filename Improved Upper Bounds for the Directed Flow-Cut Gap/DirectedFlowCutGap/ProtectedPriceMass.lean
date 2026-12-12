import DirectedFlowCutGap.ForbiddenReach

/-! Protect a set of replacement paths instead of paying for every
forbidden coordinate separately. The search itself is unchanged. -/
namespace DirectedFlowCutGap.ProtectedPriceMass
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight Good)
open ShortFamilyOriginalFactor (factor)
open ShortFamilySearch (run)
open ShortFamilyBenchmark (target)
open ShortListTrial (ban apart)
open ShortPriceMass (rounding)
open ForbiddenPriceMass (penalize)
open ForbiddenReach (Covers restore)
open AllowedPriceLaw (Feasible)
variable {n : ℕ} {A : Adjacency n} {w : Weights n} {T a : ℕ} {C : Finset (Edge n)}

def weight (A : Adjacency n) (w : Weights n) (C : Finset (Edge n)) :=
  ∑ e ∈ C, originalWeight A w e

theorem feasible (routes : Covers (graph A) (ban (target A w a) T) C)
    (fits : (factor A w : ℝ)*(1+(a : ℝ)*(weight A w C : ℝ)) ≤ a) :
    Feasible (Good A w) (target A w a) T := by
  let B := ban (target A w a) T
  let u (e : Edge n) := (originalWeight A w e : ℝ)
  let f : ℝ := factor A w
  have bound : f*(1+(a : ℝ)*∑ e ∈ C, u e) ≤ a := by
    simpa only [weight,NNRat.cast_sum,u,f] using fits
  have small : f * (∑ e ∈ C, u e) < 1 := by
    by_cases pos : f = 0
    · rw [pos,zero_mul]; norm_num
    have gt : 0 < f := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm pos)
    by_contra! large
    have key := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α:=ℝ) a)
    linarith only [key,gt,bound]
  intro c hc
  obtain ⟨X,⟨⟨edges,cut⟩,legal⟩,fee⟩ :=
    penalize (rounding A w) C small bound (fun _ => NNRat.cast_nonneg _) c hc
  refine ⟨X \ B,⟨⟨Finset.Subset.trans Finset.sdiff_subset edges,restore routes legal cut⟩,
    (apart _ _ _).mp (Finset.disjoint_left.mpr fun _ he => (Finset.mem_sdiff.mp he).2)⟩,?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun e _ _ => hc e)).trans (fee.trans_eq ?_)
  rw [mwPotential,mwPotential,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [target,NNRat.cast_mul,NNRat.cast_natCast]
  ring

theorem lower (size : n ≤ T) (pos : 0 < T) (below : a < (run A w T).level)
    (routes : Covers (graph A) (ban (target A w a) T) C) :
    (a : ℝ)/(1+(a : ℝ)*(weight A w C : ℝ)) < (factor A w : ℝ) := by
  rw [div_lt_iff₀ (by positivity)]
  exact lt_of_not_ge fun fits => below.not_ge
    (ShortPriceObstruction.level_le size pos (feasible routes fits))

theorem at_most_twice (size : n ≤ T) (pos : 0 < T)
    (routes : Covers (graph A) (ban (target A w ((run A w T).level-1)) T) C)
    (small : (((run A w T).level-1 : ℕ) : ℝ) * (weight A w C : ℝ) ≤ 1) :
    (run A w T).level ≤ 2 * factor A w := by
  by_cases zero : (run A w T).level = 0
  · rw [zero]; exact Nat.zero_le _
  let k := (run A w T).level-1
  have h := lower size pos (show k < (run A w T).level by unfold k; omega) routes
  rw [div_lt_iff₀ (by positivity)] at h
  have le := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) (factor A w))
  have lt : (k : ℝ) < 2*(factor A w : ℝ) := by unfold k at *; linarith
  have bound : k < 2 * factor A w := by exact_mod_cast lt
  unfold k at bound
  omega

end DirectedFlowCutGap.ProtectedPriceMass
