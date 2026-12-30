import OnlineReachabilityPreservers.SectionFourScale

/-! Finite form of footnote 4, and the two comparisons for n plus
an envelope of positive powers. Only stored tables need certificates. -/
namespace OnlineReachabilityPreservers.SectionFour
open Finset
variable {V : Type*} [LinearOrder V] {b K n : ℕ} {g : ℕ → ℝ} {r s C : ℝ}
variable (choose : PathRule V) (Q : Arcs V) (F : ℕ → ℕ)

theorem footnote (hb : 0 < b) (hK : 0 < K) (fits : Q.card ≤ K)
    (cert : ∀ j ≤ last b K, KnownBudgetCertified choose Q (dyadicQuota b j) (F (dyadicQuota b j)))
    (D : List (V × V)) (sub : ∀ d ∈ D, d ∈ Q) (A B : ℕ) (target : ℕ → ℕ)
    (sum : D ≠ [] → let j := level b K (D.length-1)
      (∑ i ∈ range (j+1), F (dyadicQuota b i)) ≤ A * F (dyadicQuota b j))
    (compare : D ≠ [] → F (dyadicQuota b (level b K (D.length-1))) ≤ B * target D.length) :
    (output choose Q F b K D).card ≤ 2*A*B*target D.length := by
  by_cases zero : D = []
  · simp [zero,output]
  apply (finiteSum choose Q F hb hK fits cert D sub).trans
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left 2 ((sum zero).trans
    (Nat.mul_le_mul_left A (compare zero)))).trans_eq (by ring)

theorem levelBound (a : Rate g r s) (hr : 1 < r) (hs : 1 ≤ s)
    (hC : 0 ≤ C) (hK : 0 < K)
    (test : ℕ → Bool) (correct : ∀ q, 0 < q → q ≤ K → (test q = true ↔ n ≤ g q))
    (base : b = start K test)
    (upper : ∀ j ≤ last b K, (F (dyadicQuota b j) : ℝ) ≤ C*(n + g (dyadicQuota b j)))
    {p : ℕ} (live : 0 < p) :
    let j := level b K (p-1)
    (∑ i ∈ range (j+1), 2 * (F (dyadicQuota b i) : ℝ)) ≤
      4*C*(r/(r-1))*s*(n + g p) := by
  have spec := startSpec hK test
  rw [← base] at spec
  obtain ⟨hb,le,hit,_⟩ := spec
  let j := level b K (p-1)
  have hj : j ≤ last b K := stored hb _ _
  have hs0 : 0 ≤ s := by linarith
  have gp := a.nonneg p
  have largeR : 1 ≤ r/(r-1) := (le_div_iff₀ (by linarith : 0 < r-1)).mpr (by linarith)
  have nr : 0 ≤ r/(r-1) := by linarith
  change (∑ i ∈ range (j+1), 2 * (F (dyadicQuota b i) : ℝ)) ≤ _
  by_cases small : min p K ≤ b
  · have first : j = 0 := by
      have eq : j = indexLevel b (min p K - 1) := used b K p
      rw [eq]
      exact Nat.eq_zero_of_le_zero (indexLevel_le_of_cover hb (by simp [dyadicQuota]; omega))
    rw [first,sum_range_one]
    have u := upper 0 (Nat.zero_le _)
    simp only [dyadicQuota,pow_zero,mul_one] at u ⊢
    have h : g b ≤ s*(n + g p) := by
      rw [base]
      apply (initial a hs hK test correct).trans
      exact max_le ((a.mono live).trans ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans
        (le_mul_of_one_le_left (by positivity) hs))) (mul_le_mul_of_nonneg_left (by linarith) hs0)
    have nle : (n : ℝ) ≤ s*(n + g p) :=
      (le_add_of_nonneg_right gp).trans (le_mul_of_one_le_left (by positivity) hs)
    calc
      _ ≤ 4*C*1*s*(n + g p) := by
        nlinarith only [u,mul_le_mul_of_nonneg_left (add_le_add nle h) hC]
      _ ≤ _ := by gcongr
  have long := lt_of_not_ge small
  have cross : (n : ℝ) ≤ g b := (correct b hb le).mp (hit (lt_min_iff.mp long).2)
  have close : dyadicQuota b j < 2*min p K := by
    rw [show j = indexLevel b (min p K-1) from used b K p]
    exact (finalQuota_strict hb long).2
  have endBound : g (dyadicQuota b j) ≤ s*(n + g p) :=
    (a.mono (close.le.trans (Nat.mul_le_mul_left 2 (min_le_left ..)))).trans
      ((a.upper p).trans (mul_le_mul_of_nonneg_left (by linarith) hs0))
  have per (i : ℕ) (m : i ∈ range (j+1)) :
      2 * (F (dyadicQuota b i) : ℝ) ≤ 4*C*g (dyadicQuota b i) := by
    have u := upper i ((Nat.le_of_lt_succ (mem_range.mp m)).trans hj)
    have floor : (n : ℝ) ≤ g (dyadicQuota b i) :=
      cross.trans (a.mono (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^i)))
    nlinarith only [u,mul_le_mul_of_nonneg_left floor hC]
  apply (sum_le_sum per).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((geometric a hr b j).trans
    (mul_le_mul_of_nonneg_left endBound nr)) (by positivity : 0 ≤ 4*C)).trans_eq (by ring)

theorem powerBound (a : Rate g r s) (hr : 1 < r) (hs : 1 ≤ s)
    (hC : 0 ≤ C) (hK : 0 < K) (fits : Q.card ≤ K)
    (test : ℕ → Bool) (correct : ∀ q, 0 < q → q ≤ K → (test q = true ↔ n ≤ g q))
    (base : b = start K test)
    (cert : ∀ j ≤ last b K, KnownBudgetCertified choose Q (dyadicQuota b j) (F (dyadicQuota b j)))
    (upper : ∀ j ≤ last b K, (F (dyadicQuota b j) : ℝ) ≤ C*(n + g (dyadicQuota b j)))
    (D : List (V × V)) (sub : ∀ d ∈ D, d ∈ Q) :
    ((output choose Q F b K D).card : ℝ) ≤ 4*C*(r/(r-1))*s*(n + g D.length) := by
  by_cases empty : D = []
  · have nil : (output choose Q F b K D).card = 0 := by simp [empty,output]
    rw [nil,Nat.cast_zero,empty,List.length_nil]
    have := a.nonneg 0
    have : 0 < r-1 := by linarith
    have : 0 < r := by linarith
    have : 0 < s := by linarith
    positivity
  have hb : 0 < b := base.symm ▸ (startSpec hK test).1
  have sum := finiteSum choose Q F hb hK fits cert D sub
  apply le_trans _ (levelBound F a hr hs hC hK test correct base upper (List.length_pos_iff.mpr empty))
  exact_mod_cast sum

end OnlineReachabilityPreservers.SectionFour
