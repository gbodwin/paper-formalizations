import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OnlineReachabilityPreservers.SectionFourTables

/-! The first positive crossing on [1,K], with fallback K. The test
is an input, so no decision procedure for arbitrary real numbers is assumed. -/
namespace OnlineReachabilityPreservers.SectionFour
open Finset
variable {K n : ℕ} {g f : ℕ → ℝ} {r s : ℝ}

def candidates (K : ℕ) (test : ℕ → Bool) :=
  insert K ((Icc 1 K).filter fun q => test q)

def start (K : ℕ) (test : ℕ → Bool) := (least? (candidates K test)).getD K

theorem startSpec (hK : 0 < K) (test : ℕ → Bool) :
    let b := start K test
    0 < b ∧ b ≤ K ∧ (b < K → test b = true) ∧ ∀ q, 0 < q → q < b → test q ≠ true := by
  obtain ⟨b,eq⟩ := least?_some (show (candidates K test).Nonempty from ⟨K,mem_insert_self ..⟩)
  simp only [start,eq,Option.getD_some]
  have bound := least?_le eq (show K ∈ candidates K test from mem_insert_self ..)
  have whereB := mem_insert.mp (least?_mem eq)
  refine ⟨whereB.elim (fun h => h.symm ▸ hK) (fun m => (mem_Icc.mp (mem_filter.mp m).1).1),
    bound,fun h => (mem_filter.mp (whereB.resolve_left h.ne)).2,?_⟩
  intro q pos lt hit
  exact lt.not_ge (least?_le eq (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨pos,lt.le.trans bound⟩,hit⟩)))

theorem fallback (hK : 0 < K) (test : ℕ → Bool)
    (noneHit : ∀ q, 0 < q → q ≤ K → test q ≠ true) : start K test = K := by
  obtain ⟨pos,le,hit,_⟩ := startSpec hK test
  exact le.eq_or_lt.resolve_right fun h => noneHit _ pos le (hit h)

structure Rate (g : ℕ → ℝ) (r s : ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ g q
  mono : Monotone g
  lower : ∀ q, r*g q ≤ g (2*q)
  upper : ∀ q, g (2*q) ≤ s*g q

theorem power {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (lo : r ≤ (2:ℝ)^a) (hi : (2:ℝ)^a ≤ s) :
    Rate (fun q => c*(q:ℝ)^a) r s := by
  have eq (q : ℕ) : c*((↑(2*q) : ℝ)^a) = (2:ℝ)^a*(c*(q:ℝ)^a) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    ring
  refine ⟨fun _ => by positivity,?_,?_,?_⟩
  · intro i j le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast le) ha.le) hc
  · intro q
    rw [eq]
    exact mul_le_mul_of_nonneg_right lo (by positivity)
  · intro q
    rw [eq]
    exact mul_le_mul_of_nonneg_right hi (by positivity)

theorem Rate.add (a : Rate g r s) (b : Rate f r s) : Rate (fun q => g q + f q) r s := by
  refine ⟨fun q => add_nonneg (a.nonneg q) (b.nonneg q),fun _ _ h => add_le_add (a.mono h) (b.mono h),
    fun q => ?_,fun q => ?_⟩
  · rw [mul_add]; exact add_le_add (a.lower q) (b.lower q)
  · rw [mul_add]; exact add_le_add (a.upper q) (b.upper q)

theorem Rate.peak (a : Rate g r s) (b : Rate f r s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (fun q => max (g q) (f q)) r s := by
  refine ⟨fun q => (a.nonneg q).trans (le_max_left ..),fun _ _ h => max_le_max (a.mono h) (b.mono h),
    fun q => ?_,fun q => ?_⟩
  · rw [mul_max_of_nonneg _ _ hr]; exact max_le_max (a.lower q) (b.lower q)
  · rw [mul_max_of_nonneg _ _ hs]; exact max_le_max (a.upper q) (b.upper q)

theorem Rate.smaller (a : Rate g r s) (b : Rate f r s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Rate (fun q => min (g q) (f q)) r s := by
  refine ⟨fun q => le_min (a.nonneg q) (b.nonneg q),fun _ _ h => min_le_min (a.mono h) (b.mono h),
    fun q => ?_,fun q => ?_⟩
  · rw [mul_min_of_nonneg _ _ hr]; exact min_le_min (a.lower q) (b.lower q)
  · rw [mul_min_of_nonneg _ _ hs]; exact min_le_min (a.upper q) (b.upper q)

theorem geometric (a : Rate g r s) (hr : 1 < r) (b j : ℕ) :
    (∑ i ∈ range (j+1), g (dyadicQuota b i)) ≤ r/(r-1) * g (dyadicQuota b j) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < r-1)]
  induction j with
  | zero =>
    rw [sum_range_one]
    linarith only [a.nonneg (dyadicQuota b 0)]
  | succ j ih =>
    rw [sum_range_succ,dyadicQuota_succ]
    linarith only [ih,a.lower (dyadicQuota b j)]

theorem initial (a : Rate g r s) (hs : 1 ≤ s) (hK : 0 < K)
    (test : ℕ → Bool) (correct : ∀ q, 0 < q → q ≤ K → (test q = true ↔ n ≤ g q)) :
    g (start K test) ≤ max (g 1) (s*n) := by
  let b := start K test
  obtain ⟨pos,le,_,before⟩ := startSpec hK test
  by_cases one : b = 1
  · change g b ≤ _
    rw [one]
    exact le_max_left ..
  have big : 1 < b := lt_of_le_of_ne pos (Ne.symm one)
  have prior := before (b-1) (by omega) (by omega)
  have below := lt_of_not_ge fun h => prior ((correct (b-1) (by omega) (by omega)).mpr h)
  exact le_trans ((a.mono (show b ≤ 2*(b-1) by omega)).trans (a.upper _))
    ((mul_le_mul_of_nonneg_left below.le (by linarith : 0 ≤ s)).trans (le_max_right ..))

end OnlineReachabilityPreservers.SectionFour
