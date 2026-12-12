import DirectedFlowCutGap.ForbiddenReduction

/-! Reduce the forbidden graph before computing the certificate. For a
given level the numerical loss cannot increase under this operation. -/
namespace DirectedFlowCutGap.ReducedForbiddenMass
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalWeight)
open RationalExactEdgeOracle (Edge)
open ShortListTrial (ban)
open ShortFamilyBenchmark (target)
open ShortFamilyOriginalFactor (factor)
open ShortFamilySearch (run)
open ForbiddenReduction (reduce reduce_spec)
open ProtectedPriceMass (weight)
variable {n : ℕ}

def support (A : Adjacency n) (w : Weights n) (T a : ℕ) :=
  reduce A (ban (target A w a) T)

def scaled (A : Adjacency n) (w : Weights n) (T a : ℕ) :=
  (a : ℚ≥0) * weight A w (support A w T a)

theorem no_more (A : Adjacency n) (w : Weights n) (T a : ℕ) :
    scaled A w T a ≤ (a : ℚ≥0) * ShortPriceMass.mass A w T a := by
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact Finset.sum_le_sum_of_subset_of_nonneg
    ((reduce_spec A (ban (target A w a) T)).1.trans Finset.inter_subset_left)
    (fun _ _ _ => zero_le)

theorem small_of_card {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (pos : 0 < T) (few : (support A w T a).card ≤ T) :
    scaled A w T a ≤ 1 := by
  have subset := (reduce_spec A (ban (target A w a) T)).1.trans Finset.inter_subset_left
  rw [scaled,weight,Finset.mul_sum]
  calc
    _ ≤ ∑ _e ∈ support A w T a, (T : ℚ≥0)⁻¹ :=
      Finset.sum_le_sum fun e he => (show target A w a e < _ from (Finset.mem_filter.mp (subset he)).2).le
    _ = ((support A w T a).card : ℚ≥0) / T := by simp [nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ 1 := (div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr (by simpa using (Nat.cast_le (α:=ℚ≥0)).mpr few)

theorem lower {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (size : n ≤ T) (pos : 0 < T) (below : a < (run A w T).level) :
    (a : ℚ≥0)/(1 + scaled A w T a) < (factor A w : ℚ≥0) := by
  rw [← NNRat.cast_lt (K:=ℝ),scaled,NNRat.cast_div,NNRat.cast_add,NNRat.cast_mul,
    NNRat.cast_natCast,NNRat.cast_natCast,NNRat.cast_one]
  exact ProtectedPriceMass.lower size pos below (reduce_spec A _).2

def overhead (A : Adjacency n) (w : Weights n) (T : ℕ) :=
  1 + ⌈scaled A w T ((run A w T).level-1)⌉₊

theorem improves (A : Adjacency n) (w : Weights n) (T : ℕ) :
    overhead A w T ≤ ObservedPriceLoss.overhead A w T :=
  Nat.add_le_add_left (Nat.ceil_mono (no_more A w T _)) 1

theorem level (A : Adjacency n) (w : Weights n) {T : ℕ} (size : n ≤ T) (pos : 0 < T) :
    (run A w T).level ≤ overhead A w T * factor A w := by
  by_cases z : (run A w T).level = 0
  · rw [z]; exact Nat.zero_le _
  let a := (run A w T).level - 1
  have strict := lower size pos (show a < (run A w T).level by unfold a; omega)
  rw [div_lt_iff₀ (by positivity)] at strict
  have rounded := strict.trans_le (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) (Nat.le_ceil (scaled A w T a))) zero_le)
  rw [mul_comm] at rounded
  have h : a < (1 + ⌈scaled A w T a⌉₊) * factor A w := by exact_mod_cast rounded
  change (run A w T).level ≤ (1 + ⌈scaled A w T a⌉₊) * factor A w
  have h' : (run A w T).level = a+1 := by unfold a; omega
  exact h'.le.trans h

end DirectedFlowCutGap.ReducedForbiddenMass
