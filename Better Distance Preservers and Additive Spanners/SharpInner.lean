import DenseLocal
namespace Better.Balls
open Real
universe u

theorem local_density {m e : ℝ} (one : 1 ≤ e) (low : e^2 ≤ m) :
    ∃ x : ℝ, 1 ≤ x ∧ x ≤ m^(1/3:ℝ) ∧ x ≤ e ∧ e ≤ x^2 := by
  have h : 1 ≤ m := (one_le_pow₀ one).trans low
  let t := m^(1/3:ℝ)
  have ht : 1 ≤ t := one_le_rpow h (by norm_num)
  refine ⟨min e t,le_min one ht,min_le_right _ _,min_le_left _ _,?_⟩
  rcases le_total e t with a|a
  · rw [min_eq_left a]
    nlinarith
  rw [min_eq_right a]
  apply (pow_le_pow_iff_left₀ (by linarith) (sq_nonneg t) (by decide : 2 ≠ 0)).mp
  apply low.trans
  have cub : t^3 = m := third (by linarith)
  rw [← pow_mul,← cub]
  exact pow_le_pow_right₀ ht (by decide)

theorem local_error {m x e d : ℝ} (hm : 0 ≤ m) (hx : 1 ≤ x) (hd : 0 ≤ d)
    (bound : e ≤ x^2) (err : d ≤ m^(3/7+1/14:ℝ)/x^(9/7:ℝ)) :
    d^2*e ≤ m := by
  have xp : 0 < x := by linarith
  have up : x ≤ x^(9/7:ℝ) := by
    simpa using rpow_le_rpow_of_exponent_le hx (show (1:ℝ) ≤ 9/7 by norm_num)
  have step := (mul_le_mul_of_nonneg_left up hd).trans ((le_div_iff₀ (by positivity)).mp err)
  apply (mul_le_mul_of_nonneg_left bound (sq_nonneg d)).trans
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) step 2).trans
  rw [← rpow_mul_natCast hm]
  norm_num

/-- Input contract needed by the printed large-cluster step. Both constants
are absolute. The proof uses the independent numerical result at fixed slack. -/
theorem sharp_inner : ∃ L : ℕ, 2 ≤ L ∧ ∀ N e : ℕ, 0 < e → Internal.{u} N L 4 e := by
  obtain ⟨C,hc,sp⟩ := unit_error.{u} (show (0:ℝ) < 1/14 by norm_num)
  let L := ⌈C⌉₊+2
  have cl : C ≤ L := (Nat.le_ceil C).trans (by unfold L;push_cast;linarith)
  have hl : 2 ≤ L := by unfold L;omega
  refine ⟨L,hl,?_⟩
  intro N e he W inst G _
  let m := Fintype.card W
  by_cases large : m ≤ e
  · refine ⟨G,0,⟨le_rfl,by simp⟩,(edge_limit G).trans ?_,by simp⟩
    rw [sq]
    exact Nat.mul_le_mul_right _ (large.trans (Nat.le_mul_of_pos_left _ (by omega)))
  by_cases high : m ≤ e^2
  · obtain ⟨J,s,c⟩ := dense_local G he high
    exact ⟨J,4,s,c.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)),
      Nat.mul_le_mul_left _ (by change e ≤ m;omega)⟩
  obtain ⟨x,hx,hi,xe,bound⟩ := local_density (e := (e:ℝ)) (m := (m:ℝ))
    (by exact_mod_cast he) (by exact_mod_cast (le_of_not_ge high))
  obtain ⟨J,d,s,h,c,r⟩ := sp G x hx hi
  have ec : (J.edgeSet.ncard:ℝ) ≤ L*(e:ℝ)*m := c.trans (by
    rw [mul_right_comm (L:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right cl (by positivity)) xe (by linarith) (by positivity))
  have err : d^2*e ≤ m := by exact_mod_cast local_error (by positivity) hx (by positivity) bound r
  exact ⟨J,d,⟨s,h⟩,by exact_mod_cast ec,err.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
end Better.Balls
