import BodwinFlics.Comparison

/-!
Bodwin–Flics, arXiv:2406.04459v3, §§1.2 and 3. The approved citation
domain is 0 < ε < 1 (Le–Solomon, arXiv:2008.10582, Theorem 1.6).
The external extremal bound is a typed hypothesis throughout. We do not
introduce it or any case of the girth conjecture as an axiom.
-/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners

/-- Theorem 15, with the denominator cleared. B is uniform in ε and n. -/
def ExtremalUpper (k : ℕ) (B : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : Input n,
  ∃ H, IsSpanner X.G H X.w (stretch k ε) ∧
    (n:ℝ) * (ε * X.ratio H) ≤ B * gamma n k

def Cited15 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k → ExtremalUpper k B

/-- Theorem 3, with the kth power clearing the root, on the same domain. -/
def Cited3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 1 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : Input n,
    ∃ H, IsSpanner X.G H X.w (stretch k ε) ∧
      (ε * X.ratio H)^k ≤ C^k * (n:ℝ)

/-- The extremal estimate and Moore's bound yield the first citation
with constant 2B, independent of the order, k and ε. -/
theorem theorem3_of_theorem15 (hu : Cited15) : Cited3 := by
  obtain ⟨B,hB,h⟩ := hu
  refine ⟨2*B,by positivity,fun k hk n hn ε hε hl X => ?_⟩
  obtain ⟨H,hs,hub⟩ := h k hk n hn ε hε hl X
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmoore : gamma n k ^ k ≤ 2^k * (n:ℝ)^(k+1) := by
    unfold gamma
    exact_mod_cast extremalEdges_moore n k hk
  have hr := X.ratio_nonneg H
  refine ⟨H,hs,?_⟩
  apply (mul_le_mul_iff_right₀ (pow_pos hn' k)).mp
  calc
    _ = ((n:ℝ) * (ε * X.ratio H))^k := (mul_pow _ _ _).symm
    _ ≤ (B * gamma n k)^k := pow_le_pow_left₀ (by positivity) hub k
    _ = B^k * gamma n k ^ k := mul_pow _ _ _
    _ ≤ B^k * (2^k * (n:ℝ)^(k+1)) := mul_le_mul_of_nonneg_left hmoore (by positivity)
    _ = _ := by rw [pow_succ, mul_pow]; ring

/-- First hypothetical of Theorem 9. Even constants and cutoffs allowed
to depend on each fixed ε suffice. -/
def AllEpsilon (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ X : Input n, ∀ H, IsSpanner X.G H X.w (stretch k ε) →
        (n:ℝ) ≤ A * ε * (X.ratio H)^k

/-- Second hypothetical. Keep ε = Θ(n^(-1/(2k−1))) with both scale
inequalities. The dependence is now 1/ε. No upper cutoff on ε is assumed. -/
def FullInverse (k : ℕ) : Prop :=
  ∃ D A : ℝ, 0 < D ∧ 0 < A ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ε : ℝ) (X : Input n), 0 < ε ∧
      1 ≤ D * (ε^(2*k-1) * n) ∧ ε^(2*k-1) * n ≤ D ∧
      ∀ H, IsSpanner X.G H X.w (stretch k ε) →
        (n:ℝ) ≤ A * (ε * X.ratio H)^k

/-- The original scale alone ensures eligibility for the cited theorem. -/
theorem scale_eventually_lt_one (k : ℕ) (D : ℝ) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ ε : ℝ, ε^(2*k-1) * n ≤ D → ε < 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt D
  refine ⟨m,fun n hn ε h => ?_⟩
  by_contra! he
  have hD : D < n := hm.trans_le (Nat.cast_le.mpr hn)
  exact hD.not_ge ((le_mul_of_one_le_left (Nat.cast_nonneg n) (one_le_pow₀ he)).trans h)

variable {k : ℕ} {B : ℝ}

/-- Apply the cited result to the very same graph as the lower bound.
A single constant choice of ε, here 1/2, suffices for this branch. -/
theorem step_all_epsilon (hB : 0 < B) (upper : ExtremalUpper k B)
    (lo : AllEpsilon k) : GC k := by
  let e : ℝ := 1/2
  have he : 0 < e := by norm_num [e]
  have hl : e < 1 := by norm_num [e]
  obtain ⟨A,hA,n₀,h⟩ := lo e he hl
  refine ⟨(A*e/e^k)*B^k,by positivity,max n₀ 1,fun n hn => ?_⟩
  obtain ⟨X,hX⟩ := h n (by omega)
  obtain ⟨H,hs,hh⟩ := upper n (by omega) e he hl X
  exact comparison_constant hA.le he (X.ratio_nonneg H) (hX H hs) hh

/-- The second branch uses the actual ε selected after the order.
The shared factor cancels and the new constant stays uniform in n. -/
theorem step_full_inverse (hB : 0 < B) (upper : ExtremalUpper k B)
    (lo : FullInverse k) : GC k := by
  obtain ⟨D,A,_,hA,n₀,h⟩ := lo
  obtain ⟨m,hm⟩ := scale_eventually_lt_one k D
  refine ⟨A*B^k,by positivity,max 1 (max m n₀),fun n hn => ?_⟩
  obtain ⟨ε,X,hε,_,hub,hX⟩ := h n (by omega)
  obtain ⟨H,hs,hh⟩ := upper n (by omega) ε hε (hm n (by omega) ε hub) X
  exact comparison_inverse hA.le hε.le (X.ratio_nonneg H) (hX H hs) hh

/-- Each hypothetical keeps the predecessor instance of the conjecture. -/
def Improvement : Prop :=
  (∀ k : ℕ, 2 ≤ k → GC (k-1) → AllEpsilon k) ∨
  (∀ k : ℕ, 2 ≤ k → GC (k-1) → FullInverse k)

theorem theorem9_step (upper : ∀ k : ℕ, 2 ≤ k → ∃ B : ℝ, 0 < B ∧ ExtremalUpper k B)
    (improve : Improvement) (k : ℕ) (hk : 2 ≤ k) (prev : GC (k-1)) : GC k := by
  obtain ⟨B,hB,hu⟩ := upper k hk
  rcases improve with h|h
  · exact step_all_epsilon hB hu (h k hk prev)
  · exact step_full_inverse hB hu (h k hk prev)

/-- Section 3 with its cited k = 2 base explicitly supplied. -/
theorem theorem9_with_base (base : GC 2)
    (upper : ∀ k : ℕ, 2 ≤ k → ∃ B : ℝ, 0 < B ∧ ExtremalUpper k B)
    (improve : Improvement) : ∀ k : ℕ, 1 ≤ k → GC k :=
  girth_induction base (fun k hk => theorem9_step upper improve k (by omega))

/-- Theorem 9. The step itself at k = 2 and the clique case GC(1)
discharge the base, so no additional girth hypothesis is necessary. -/
theorem theorem9 (citation : Cited15) (improve : Improvement) :
    ∀ k : ℕ, 1 ≤ k → GC k := by
  obtain ⟨B,hB,hu⟩ := citation
  have upper : ∀ k : ℕ, 2 ≤ k → ∃ B : ℝ, 0 < B ∧ ExtremalUpper k B :=
    fun k hk => ⟨B,hB,hu k (by omega)⟩
  exact theorem9_with_base (theorem9_step upper improve 2 le_rfl gc_one) upper improve

end BodwinFlics
