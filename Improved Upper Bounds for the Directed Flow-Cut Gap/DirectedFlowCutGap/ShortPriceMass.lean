import DirectedFlowCutGap.ForbiddenPriceMass

/-! Every probe below the returned level gives a numerical lower bound
on the original-budget gap. Only the weights of forbidden arcs enter. -/
namespace DirectedFlowCutGap.ShortPriceMass
open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open ShortFamilyBenchmark (target)
open ShortListTrial (ban apart)
open ShortFamilyOriginalFactor (factor)
open ForbiddenPriceMass (Round penalize)
open AllowedPriceLaw (Feasible)
open ShortFamilySearch (run)
variable {n : ℕ}

def mass (A : Adjacency n) (w : Weights n) (T a : ℕ) : ℚ≥0 :=
  ∑ e ∈ ban (target A w a) T, originalWeight A w e

theorem rounding (A : Adjacency n) (w : Weights n) :
    Round (Good A w) (fun e => (originalWeight A w e : ℝ)) (factor A w : ℝ) := by
  intro c hc
  obtain ⟨X,⟨sub,valid⟩,price⟩ := (ExactFlowCutGap.efg_bound n _ (graph A) (weights w) rfl).real_cost_round c hc
  refine ⟨X,⟨sub,fun s t d => valid s t ((demands_iff A w (s,t)).mp d)⟩,?_⟩
  have eq (e : Edge n) : (originalWeight A w e : ℝ) =
      (actualEdgeWeight (graph A) (weights w) e : ℝ) :=
    congrArg (fun y : ℝ≥0 => (y : ℝ)) (originalWeight_eq A w e)
  simp only [eq]
  exact price

theorem feasible {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (fits : (factor A w : ℝ)*(1+(a : ℝ)*(mass A w T a : ℝ)) ≤ a) :
    Feasible (Good A w) (target A w a) T := by
  let B := ban (target A w a) T
  let u (e : Edge n) := (originalWeight A w e : ℝ)
  let f : ℝ := factor A w
  have bound : f*(1+(a : ℝ)*∑ e ∈ B, u e) ≤ a := by
    simpa only [mass,NNRat.cast_sum,B,u,f] using fits
  have small : f * (∑ e ∈ B, u e) < 1 := by
    by_cases pos : f = 0
    · rw [pos,zero_mul]; norm_num
    have gt : 0 < f := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm pos)
    by_contra! large
    have key := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α:=ℝ) a)
    linarith only [key,gt,bound]
  intro c hc
  obtain ⟨X,⟨ok,legal⟩,fee⟩ :=
    penalize (rounding A w) B small bound (fun _ => NNRat.cast_nonneg _) c hc
  refine ⟨X,⟨ok,(apart _ _ X).mp legal⟩,fee.trans_eq ?_⟩
  rw [mwPotential,mwPotential,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [target,NNRat.cast_mul,NNRat.cast_natCast]
  ring

theorem level_bound {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (size : n ≤ T) (pos : 0 < T)
    (fits : (factor A w : ℝ)*(1+(a : ℝ)*(mass A w T a : ℝ)) ≤ a) :
    (run A w T).level ≤ a := ShortPriceObstruction.level_le size pos (feasible fits)

theorem lower {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (size : n ≤ T) (pos : 0 < T) (below : a < (run A w T).level) :
    (a : ℝ)/(1+(a : ℝ)*(mass A w T a : ℝ)) < (factor A w : ℝ) := by
  rw [div_lt_iff₀ (by positivity)]
  exact lt_of_not_ge (fun fits => below.not_ge (level_bound size pos fits))

end DirectedFlowCutGap.ShortPriceMass
