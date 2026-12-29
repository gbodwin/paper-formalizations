import GraphRegularity.Matrix

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity
variable {V L : Type} [Fintype V] [Fintype L]

def Within (f : V → L) (C : L × L → Cut V) : Prop :=
  ∀ b p, inside (C b) p → (f p.1, f p.2) = b

def tests (A : Mat V) (C : L × L → Cut V) : ℝ := ∑ b, |rect A (C b)|

theorem triangle (A B : Mat V) (C : L × L → Cut V) :
    tests (A + B) C ≤ tests A C + tests B C := by
  unfold tests
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  have h : rect (A + B) (C b) = rect A (C b) + rect B (C b) := by
    unfold rect
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split <;> simp
  rw [h]
  exact abs_add_le _ _

theorem tests_le (A : Mat V) {f : V → L} {C : L × L → Cut V} (h : Within f C) :
    tests A C ≤ ∑ p, |A p| := by
  have h' : ∀ b, |rect A (C b)| ≤ ∑ p, if (f p.1,f p.2) = b then |A p| else 0 := by
    intro b
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p _
    by_cases u : inside (C b) p
    · simp [u, h b p u]
    · simp [u]
      split <;> simp
  unfold tests
  apply (sum_le_sum (fun b _ => h' b)).trans
  rw [sum_comm]
  simp

variable (A : Mat V) {d : V → ℝ} (hd : ∀ v, 0 < d v)

theorem lemma8 (i j : ℕ) {f : V → L} {C : L × L → Cut V} (h : Within f C)
    (hd : ∀ v, 0 < d v) :
    tests (full d (output A d j) - full d (output A d i)) C ≤
    mass d * ‖approx (input A d) (atom d) j - approx (input A d) (atom d) i‖ := by
  apply (tests_le _ h).trans
  let z := approx (input A d) (atom d) j - approx (input A d) (atom d) i
  have he : ∀ p, (full d (output A d j) - full d (output A d i)) p = root d p * z p := by
    intro p
    have h1 := residual_entry A hd i p
    have h2 := residual_entry A hd j p
    simp only [Pi.sub_apply, PiLp.sub_apply] at h1 h2
    simp only [Pi.sub_apply,z,PiLp.sub_apply]
    linarith
  simp_rw [he, abs_mul, abs_of_pos (root_pos hd _)]
  apply le_of_sq_le_sq _ (mul_nonneg (mass_nn hd) (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, ← root_sum hd]
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (root d) (fun p => |z p|)

def tower (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => let q := tower k t; q + 1 + (4 ^ q) ^ 4 * k

theorem tower_mono (k : ℕ) : StrictMono (tower k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tower]
  exact Nat.lt_add_right _ (Nat.lt_succ_self _)

theorem tower_scale (k t : ℕ) :
    ((4:ℝ) ^ tower k t) ^ 2 * Real.sqrt k ≤ Real.sqrt (tower k (t+1)) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← pow_mul]
  norm_num
  exact_mod_cast (show (4 ^ tower k t)^4 * k ≤ tower k (t+1) by
    rw [tower]
    exact Nat.le_add_left _ _)

theorem small_window {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ]
    (x : Vec ι) (a : κ → Vec ι) (k : ℕ) (hk : 0 < k) :
    ∃ t < k, ‖approx x a (tower k (t+1)) - approx x a (tower k t)‖ * Real.sqrt k ≤
      ‖approx x a (tower k k)‖ := by
  let g := fun t => ‖approx x a (tower k t)‖ ^ 2
  have hs : ∑ i ∈ range k, (g (i+1) - g i) ≤ g k := by
    rw [sum_range_sub]
    exact sub_le_self _ (sq_nonneg _)
  obtain ⟨t,ht,ht'⟩ := exists_le_of_sum_le
    (s := range k) (f := fun i => (g (i+1) - g i) * k)
    (g := fun _ => g k) (nonempty_range_iff.mpr hk.ne') (by
      rw [← sum_mul, sum_const, card_range, nsmul_eq_mul, mul_comm (k:ℝ)]
      exact mul_le_mul_of_nonneg_right hs (by positivity))
  refine ⟨t, mem_range.mp ht, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), gap x a ((tower_mono k).monotone (Nat.le_succ _))]
  exact ht'

theorem pseudo_mono {r s : ℕ} {B : ℝ} (h : Pseudo A d r B) (hs : s ≤ r) :
    Pseudo A d s B := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  exact mul_le_mul_of_nonneg_left
    (le_of_sq_le_sq (energy_mono _ _ hs) (norm_nonneg _)) (mass_nn h.1)

theorem theorem12 {k : ℕ} {B : ℝ} (hk : 0 < k) (h : Pseudo A d (tower k k) B) :
    ∃ i ≤ tower k k, ∃ f : V → Label i,
    (∀ p q : V × V, f p.1 = f q.1 → f p.2 = f q.2 → output A d i p = output A d i q) ∧
    ∀ C, Within f C → tests (A - full d (output A d i)) C * Real.sqrt k ≤ 2 * B := by
  let x := input A d
  let a := atom d
  obtain ⟨t,ht,hw⟩ := small_window x a k hk
  let q := tower k t
  let r := tower k (t+1)
  have hqr : q < r := tower_mono k (Nat.lt_succ_self _)
  have hr : r ≤ tower k k := (tower_mono k).monotone ht
  obtain ⟨j,hj,he⟩ := lemma10 A (Nat.zero_le q |>.trans_lt hqr) (pseudo_mono A h hr)
  let i := min q j
  have hi : i ≤ q := min_le_left _ _
  have hij : i ≤ j := min_le_right _ _
  obtain ⟨D,c,hc⟩ := cuts A h.1 i
  obtain ⟨f,hf⟩ := refinement D c hc
  refine ⟨i,hi.trans (hqr.le.trans hr),f,hf,fun C hC => ?_⟩
  let H := fun n => full d (output A d n)
  have first : tests (A - H j) C * Real.sqrt k ≤ B := by
    have b : tests (A - H j) C * Real.sqrt r ≤ ((4:ℝ)^i)^2 * B := by
      unfold tests
      rw [sum_mul]
      apply (sum_le_sum (fun l _ => he (C l))).trans
      simp [Fintype.card_prod, sq]
    have hs : ((4:ℝ)^i)^2 * Real.sqrt k ≤ Real.sqrt r :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi) 2)
          (Real.sqrt_nonneg _)).trans (tower_scale k t)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((4:ℝ)^i)^2)
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hs (sum_nonneg fun _ _ => abs_nonneg _)).trans b
  have second : tests (H j - H i) C * Real.sqrt k ≤ B := by
    have hz : ‖approx x a j - approx x a i‖ ≤ ‖approx x a r - approx x a q‖ := by
      rcases le_total q j with hq|hq
      · have ei : i = q := min_eq_left hq
        rw [ei]
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [gap x a hq, gap x a hqr.le]
        exact sub_le_sub (energy_mono x a hj.le) le_rfl
      · have ei : i = j := min_eq_right hq
        simp [ei]
    apply (mul_le_mul_of_nonneg_right (lemma8 A i j hC h.1) (Real.sqrt_nonneg _)).trans
    rw [mul_assoc]
    apply le_trans _ h.2
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)).trans hw) (mass_nn h.1)
  have htri := triangle (A - H j) (H j - H i) C
  rw [sub_add_sub_cancel] at htri
  apply (mul_le_mul_of_nonneg_right htri (Real.sqrt_nonneg _)).trans
  rw [add_mul, two_mul]
  exact add_le_add first second

end GraphRegularity
