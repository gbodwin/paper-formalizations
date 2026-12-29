import PublicGoods.RationalLP
set_option autoImplicit false
namespace PublicGoods.Exact
variable {n k : ℕ}

abbrev Data (n k : ℕ) := Fin n → Fin (k+1) → Row n

def payQ (D : Data n k) (x : QV n) (i : Fin n) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => (D i j).evalQ x

noncomputable def pay (D : Data n k) (x : RV n) (i : Fin n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => (D i j).eval x

theorem pay_le (D : Data n k) (x : RV n) (i : Fin n) (j : Fin (k+1)) :
    pay D x i ≤ (D i j).eval x := Finset.inf'_le _ (Finset.mem_univ j)

theorem le_pay (D : Data n k) (x : RV n) (i : Fin n) (v : ℝ) :
    v ≤ pay D x i ↔ ∀ j, v ≤ (D i j).eval x := by simp [pay,Finset.le_inf'_iff]

theorem cast_pay (D : Data n k) (x : QV n) (i : Fin n) :
    (payQ D x i : ℝ) = pay D (liftQ x) i := by
  apply le_antisymm
  · rw [le_pay]
    intro j
    rw [← Row.cast_eval,Rat.cast_le]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => (D i j).evalQ x)
  rw [payQ,hj,Row.cast_eval]
  exact pay_le _ _ _ _

theorem pay_cont (D : Data n k) : Continuous (pay D) := by
  apply continuous_pi
  intro i
  have h := Continuous.finset_inf' (f := fun j => (D i j).eval) Finset.univ_nonempty
    (fun j _ => (continuous_const.add (continuous_finsetSum _ fun t _ =>
      continuous_const.mul (continuous_apply t))))
  convert h using 1
  ext x
  simp only [Finset.inf'_apply,pay]

theorem affine (r : Row n) (x y : RV n) (s t : ℝ) (hst : s+t=1) :
    r.eval (s • x + t • y) = s*r.eval x + t*r.eval y := by
  simp only [Row.eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  have h : (r.bias : ℝ) = s*r.bias + t*r.bias := by rw [← add_mul,hst,one_mul]
  conv_lhs => enter [1]; rw [h]
  simp only [mul_comm,mul_assoc]
  ring

theorem pay_conc (D : Data n k) (i : Fin n) : ConcaveOn ℝ Box (fun x => pay D x i) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t hs ht he
  apply (le_pay _ _ _ _).mpr
  intro j
  rw [affine _ _ _ _ _ he]
  exact add_le_add (mul_le_mul_of_nonneg_left (pay_le _ _ _ _) hs)
    (mul_le_mul_of_nonneg_left (pay_le _ _ _ _) ht)

theorem externality (D : Data n k)
    (h : ∀ i j t, t ≠ i → 0 < (D i j).coeff t)
    {x y : RV n} (hxy : x < y) (i : Fin n) (he : x i = y i) :
    pay D x i < pay D y i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => (D i j).eval y)
  unfold pay at *
  rw [hj]
  apply lt_of_le_of_lt (pay_le D x i j)
  apply add_lt_add_right
  apply Finset.sum_lt_sum
  · intro t _
    by_cases e : t = i
    · simp [e,he]
    exact mul_le_mul_of_nonneg_left (hxy.le t) (Rat.cast_nonneg.mpr (h i j t e).le)
  obtain ⟨t,ht⟩ := (Pi.lt_def.mp hxy).2
  exact ⟨t,Finset.mem_univ _,mul_lt_mul_of_pos_left ht (Rat.cast_pos.mpr
    (h i j t (by rintro rfl; exact ht.ne he)))⟩

end PublicGoods.Exact
