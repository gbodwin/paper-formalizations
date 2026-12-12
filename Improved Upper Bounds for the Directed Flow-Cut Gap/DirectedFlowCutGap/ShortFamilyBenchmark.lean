import DirectedFlowCutGap.OneSidedBisection
import DirectedFlowCutGap.WeakDecompositionHeavyPathCut

/-! A single computable cut initializes bisection. A refused level
rules out every smaller integer coefficient for the short comparator. -/
namespace DirectedFlowCutGap.ShortFamilyBenchmark

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good weightQ originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortListPrices (freq Witness)
open ShortListPlay (rounds)
open ExactFlowCutGap (heavyEdges mem_heavyEdges heavyEdges_cut_of_avoiding_path_bound)

variable {n : ℕ}

def target (A : Adjacency n) (w : Weights n) (a : ℕ) (e : Edge n) :=
  (a : ℚ≥0)*originalWeight A w e

def initial (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  Finset.univ.filter fun e => A[e.1.val][e.2.val] && decide (1 ≤ (n : ℚ≥0) * weightQ w e)

theorem initial_eq (A : Adjacency n) (w : Weights n) :
    initial A w = heavyEdges (graph A) (weights w) (n : ℝ) := by
  ext e
  simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true,
    decide_eq_true_eq,mem_heavyEdges,mem_graphEdges]
  change _ ∧ _ ↔ A[e.1.val][e.2.val] = true ∧
    1 ≤ (n : ℝ) * ((weightQ w e : ℝ≥0) : ℝ)
  norm_cast

theorem initial_good (A : Adjacency n) (w : Weights n) : Good A w (initial A w) := by
  rw [initial_eq]
  refine ⟨fun e he => ((mem_heavyEdges ..).mp he).1,?_⟩
  have valid := heavyEdges_cut_of_avoiding_path_bound (graph A) (weights w) (n : ℝ)
    (Nat.cast_nonneg _) (by
      intro s t _ p _
      have hops := p.edgeLength_lt_card
      rw [Fintype.card_fin] at hops
      rw [p.card_edges]
      exact_mod_cast hops.le)
  exact fun s t d => valid s t ((demands_iff A w (s,t)).mp d)

theorem initial_bound (A : Adjacency n) (w : Weights n) (e : Edge n) :
    freq [initial A w] e ≤ (target A w n e : ℝ) := by
  by_cases he : e ∈ initial A w
  · have facts := (Finset.mem_filter.mp he).2
    rw [Bool.and_eq_true] at facts
    have paid : 1 ≤ (n : ℚ≥0) * weightQ w e := of_decide_eq_true facts.2
    rw [target,originalWeight,ite_eq_left facts.1]
    refine (ShortListPrices.freq_le_one (by simp) e).trans ?_
    exact_mod_cast paid
  · simp [freq,he]
    positivity

def Meets (A : Adjacency n) (w : Weights n) (T a : ℕ) (L : List (Finset (Edge n))) : Prop :=
  0 < L.length ∧ L.length ≤ rounds T ∧
    (∀ X ∈ L, Good A w X) ∧ ∀ e, freq L e ≤ 4*(target A w a e : ℝ)

theorem initial_meets (A : Adjacency n) (w : Weights n) (T : ℕ) :
    Meets A w T n [initial A w] := by
  refine ⟨Nat.zero_lt_one,RationalWeakFamily.edgeRounds_pos ..,by simpa using initial_good A w,
    fun e => (initial_bound A w e).trans ?_⟩
  exact le_mul_of_one_le_left (NNRat.cast_nonneg _) (by norm_num)

def test (A : Adjacency n) (w : Weights n) (T a : ℕ) :=
  ShortListTrial.run A w (target A w a) T

theorem test_valid (A : Adjacency n) (w : Weights n) (T a : ℕ) (L : List (Finset (Edge n)))
    (hit : test A w T a = some L) : Meets A w T a L := by
  obtain ⟨pos,len,valid,bound⟩ := ShortListTrial.sound hit
  exact ⟨pos,len.le,valid,bound⟩

theorem test_miss {A : Adjacency n} {w : Weights n} {T a : ℕ} {R : List (Finset (Edge n))}
    (size : n ≤ T) (h : Witness (Good A w) (target A w a) T R)
    (k : ℕ) (miss : test A w T k = none) : k < a := by
  by_contra! le
  apply ShortListTrial.excludes size miss
  refine ⟨R,h.pos,h.short,h.valid,fun e => (h.bound e).trans ?_⟩
  exact NNRat.cast_le.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) zero_le)

end DirectedFlowCutGap.ShortFamilyBenchmark
