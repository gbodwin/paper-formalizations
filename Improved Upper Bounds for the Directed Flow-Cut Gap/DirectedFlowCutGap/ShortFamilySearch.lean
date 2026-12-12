import DirectedFlowCutGap.ShortFamilyBenchmark

/-! The algorithm has no gap parameter. Its reported integer is a
lower bound for every feasible integer coefficient at the requested
length. The returned list attains four times that integer with a
logarithmic increase in length. -/
namespace DirectedFlowCutGap.ShortFamilySearch

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortListPrices (freq Witness)
open ShortListPlay (rounds)
open ShortFamilyBenchmark (initial initial_good initial_bound target test test_valid test_miss
  Meets initial_meets)
open OneSidedBisection (Result search)

variable {n : ℕ}

def run (A : Adjacency n) (w : Weights n) (T : ℕ) : Result (List (Finset (Edge n))) :=
  let D := RationalClippedThresholdDistance.thresholdDemands A w
  search (fun a => ShortListTrial.trial A D (target A w a) T) n.size 0 n [initial A w]

theorem compare {A : Adjacency n} {w : Weights n} {T a : ℕ} {R : List (Finset (Edge n))}
    (size : n ≤ T) (h : Witness (Good A w) (target A w a) T R) :
    let z := run A w T
    z.level ≤ a ∧ z.level ≤ n ∧ Meets A w T z.level z.value ∧ z.calls ≤ n.size := by
  exact OneSidedBisection.spec (test A w T) (Meets A w T) (test_valid A w T) a
    (test_miss size h) n.size 0 n [initial A w] (Nat.zero_le _) (Nat.zero_le _)
    (by simpa using Nat.lt_size_self n) (initial_meets A w T)

theorem guaranteed (A : Adjacency n) (w : Weights n) {T : ℕ} (size : n ≤ T) (pos : 0 < T) :
    let z := run A w T
    z.level ≤ n ∧ Meets A w T z.level z.value ∧ z.calls ≤ n.size := by
  have h : Witness (Good A w) (target A w n) T [initial A w] :=
    ⟨Nat.zero_lt_one,pos,by simpa using initial_good A w,initial_bound A w⟩
  exact (compare size h).2

theorem lower_bound (A : Adjacency n) (w : Weights n) {T a : ℕ} (size : n ≤ T)
    (below : a < (run A w T).level) :
    ¬ ∃ R, Witness (Good A w) (target A w a) T R := by
  rintro ⟨R,h⟩
  exact below.not_ge (compare size h).1

theorem compete {A : Adjacency n} {w : Weights n} {T a : ℕ} {R : List (Finset (Edge n))}
    (size : n ≤ T) (h : Witness (Good A w) (target A w a) T R) :
    let z := run A w T
    z.calls ≤ n.size ∧ 0 < z.value.length ∧ z.value.length ≤ rounds T ∧
    (∀ X ∈ z.value, Good A w X) ∧
    ∀ e, freq z.value e ≤ 4*(a : ℝ)*(originalWeight A w e : ℝ) := by
  obtain ⟨better,_,⟨pos,len,valid,bnd⟩,calls⟩ := compare size h
  refine ⟨calls,pos,len,valid,fun e => (bnd e).trans ?_⟩
  rw [target,NNRat.cast_mul,NNRat.cast_natCast,← mul_assoc]
  gcongr

end DirectedFlowCutGap.ShortFamilySearch
