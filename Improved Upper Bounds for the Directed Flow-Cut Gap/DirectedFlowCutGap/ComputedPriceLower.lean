import DirectedFlowCutGap.ShortPriceMass

/-! An executable lower bound from the returned search level, reusing
one search result and summing original weights without new cut queries. -/
namespace DirectedFlowCutGap.ComputedPriceLower
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open ShortFamilyOriginalFactor (factor)
open ShortFamilySearch (run)
open ShortPriceMass (mass lower)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le)
variable {n : ℕ}

def atLevel (A : Adjacency n) (w : Weights n) (T a : ℕ) : ℕ :=
  ⌊(a : ℚ≥0)/(1+(a : ℚ≥0)*mass A w T a)⌋₊ + 1

def collect (A : Adjacency n) (w : Weights n) (T k : ℕ) : ℕ :=
  (Finset.range k).sup (atLevel A w T)

def certified (A : Adjacency n) (w : Weights n) (T : ℕ) : ℕ :=
  max (certifiedLower A w) (collect A w T (run A w T).level)

theorem point {A : Adjacency n} {w : Weights n} {T a : ℕ}
    (size : n ≤ T) (pos : 0 < T) (below : a < (run A w T).level) :
    atLevel A w T a ≤ factor A w := by
  have strict : (a : ℚ≥0)/(1+(a : ℚ≥0)*mass A w T a) < (factor A w : ℚ≥0) := by
    rw [← NNRat.cast_lt (K:=ℝ),NNRat.cast_div,NNRat.cast_add,NNRat.cast_mul,
      NNRat.cast_natCast,NNRat.cast_natCast,NNRat.cast_one]
    exact lower size pos below
  exact Nat.succ_le_of_lt (Nat.floor_lt zero_le |>.mpr strict)

theorem collects {A : Adjacency n} {w : Weights n} {T a k : ℕ}
    (below : a < k) : atLevel A w T a ≤ collect A w T k :=
  Finset.le_sup (f:=atLevel A w T) (Finset.mem_range.mpr below)

theorem valid (A : Adjacency n) (w : Weights n) {T : ℕ}
    (size : n ≤ T) (pos : 0 < T) : certified A w T ≤ factor A w := by
  apply max_le (certifiedLower_le A w)
  exact Finset.sup_le fun _ ha => point size pos (Finset.mem_range.mp ha)

theorem width (A : Adjacency n) (w : Weights n) {T : ℕ}
    (size : n ≤ T) (pos : 0 < T) : (run A w T).level ≤ n :=
  (ShortFamilySearch.guaranteed A w size pos).1

theorem easy {A : Adjacency n} {w : Weights n} {T k : ℕ}
    (small : (k : ℚ≥0) * mass A w T k ≤ 1) : k+1 ≤ 2 * atLevel A w T k := by
  let r := (k : ℚ≥0)/(1+(k : ℚ≥0)*mass A w T k)
  have h : (k : ℚ≥0) < (atLevel A w T k : ℚ≥0) * (1+(k : ℚ≥0)*mass A w T k) := by
    rw [← div_lt_iff₀ (by positivity)]
    simpa only [atLevel,Nat.cast_add,Nat.cast_one,r] using Nat.lt_floor_add_one r
  have two : 1 + (k : ℚ≥0)*mass A w T k ≤ 2 := by
    exact (add_le_add (le_refl (1 : ℚ≥0)) small).trans_eq (by norm_num)
  have ht : (k : ℚ≥0) < 2 * (atLevel A w T k : ℚ≥0) := by
    rw [mul_comm]
    exact h.trans_le (mul_le_mul_of_nonneg_left two zero_le)
  exact_mod_cast ht

theorem automatic {A : Adjacency n} {w : Weights n} {T : ℕ}
    (small : let k := (run A w T).level - 1
             (k : ℚ≥0) * mass A w T k ≤ 1) :
    (run A w T).level ≤ 2 * certified A w T := by
  unfold certified
  generalize (run A w T).level = k at small ⊢
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have le := easy (A:=A) (w:=w) (T:=T) (k:=k) small
    exact le.trans (Nat.mul_le_mul_left 2 ((collects (Nat.lt_succ_self k)).trans (le_max_right ..)))

end DirectedFlowCutGap.ComputedPriceLower
