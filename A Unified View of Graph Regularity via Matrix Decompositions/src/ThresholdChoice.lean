import GraphRegularity.Search
open Finset
namespace GraphRegularity.OneSide
open Search
variable {n : ℕ}

def val (x : Fin n → ℚ) (s : Mask n) := ∑ i, if s i then x i else 0
def merit (u v : ℚ) := u * |u| / v
def anchor (i : Fin n) (s : Mask n) : Mask n := fun j => decide (j=i) || s j
def above (x d : Fin n → ℚ) (t : ℚ) : Mask n := fun j => decide (t * d j < x j)
def free (x d : Fin n → ℚ) : Mask n := fun j => decide (d j = 0 ∧ 0 < x j)

theorem tangent {u v a b : ℚ} (hv : 0 < v) (hb : 0 < b) (hu : 0 ≤ u)
    (h : u * (v+b) ≤ 2*v*a) : merit u v ≤ merit a b := by
  have ha := nonneg_of_mul_nonneg_right ((mul_nonneg hu (add_pos hv hb).le).trans h)
    (by positivity : (0:ℚ) < 2*v)
  rw [merit,merit,abs_of_nonneg hu,abs_of_nonneg ha,div_le_div_iff₀ hv hb]
  linarith only [mul_le_mul_of_nonneg_left h hu,mul_nonneg hv.le (sq_nonneg (a-u))]

theorem negative {u v a b : ℚ} (hv : 0 < v) (hb : 0 < b) (hu : u ≤ 0)
    (hbv : b ≤ v) (h : u*b ≤ v*a) : merit u v ≤ merit a b := by
  rw [merit,merit,abs_of_nonpos hu,div_le_div_iff₀ hv hb]
  rcases le_total 0 a with ha|ha
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hu (neg_nonneg.mpr hu))
      hb.le).trans (mul_nonneg (mul_nonneg ha (abs_nonneg _)) hv.le)
  have h1 : u ≤ a := le_of_mul_le_mul_left (by
    linarith only [h,mul_le_mul_of_nonpos_left hbv hu]) hv
  rw [abs_of_nonpos ha]
  linarith only [mul_le_mul_of_nonpos_right h ha,
    mul_le_mul_of_nonpos_right h1 (mul_nonpos_of_nonpos_of_nonneg hu hb.le)]

theorem cost_nn {d : Fin n → ℚ} (hd : ∀ i, 0 ≤ d i) (s : Mask n) : 0 ≤ val d s :=
  sum_nonneg fun i _ => by split; exact hd _; exact le_rfl

theorem charged {d : Fin n → ℚ} (hd : ∀ i, 0 ≤ d i) {i : Fin n} (hi : 0 < d i)
    (s : Mask n) : 0 < val d (anchor i s) := by
  apply sum_pos'
  · intro j _
    split; exact hd _; exact le_rfl
  · exact ⟨i,mem_univ _,by simpa [anchor] using hi⟩

theorem gain (x d : Fin n → ℚ) (t : ℚ) (s : Mask n) {i : Fin n} (hi : s i) :
    let z := anchor i (above x d t)
    val x s - t * val d s ≤ val x z - t * val d z := by
  intro z
  unfold val
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  by_cases h : j=i
  · subst j
    simp [z,anchor,hi]
  simp only [z,anchor,h,decide_false,Bool.false_or,above,decide_eq_true_eq]
  split_ifs <;> linarith

-- Even if the best score is negative, one charged index and free gains suffice.
theorem free_val (x d : Fin n → ℚ) {i : Fin n} (hi : 0 < d i) :
    val d (anchor i (free x d)) = d i ∧
    val x (anchor i (free x d)) = x i + val x (free x d) := by
  have aux (f : Fin n → ℚ) : val f (anchor i (free x d)) = f i + val f (free x d) := by
    unfold val
    rw [← add_sum_erase _ _ (mem_univ i)]
    conv => rhs; rhs; rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [anchor,free,decide_true,Bool.true_or,ite_true,hi.ne',false_and,decide_false,
      Bool.false_eq_true,ite_false,zero_add]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  refine ⟨?_,aux x⟩
  rw [aux,add_eq_left]
  apply sum_eq_zero
  intro j _
  simp only [free,decide_eq_true_eq]
  split
  next h => exact h.1
  · rfl

theorem pick_one (x d : Fin n → ℚ) (hd : ∀ i, 0 ≤ d i)
    (s : Mask n) (hv : 0 < val d s) :
    ∃ i, s i ∧ 0 < d i ∧ (val x s - val x (free x d)) * d i ≤ val d s * x i := by
  have ex : ∃ i, s i ∧ 0 < d i := by
    by_contra! h
    apply hv.not_ge
    exact sum_nonpos fun i _ => by split; next hs => exact h _ hs
                                   exact le_rfl
  obtain ⟨i,his,hi⟩ := ex
  by_contra! bad
  let y := val x s - val x (free x d)
  have strict (j) (hs : s j) (hj : 0 < d j) :
      val d s * ((if s j then x j else 0) - (if free x d j then x j else 0)) <
        y * (if s j then d j else 0) := by
    simpa [hs,free,hj.ne',y] using bad j hs hj
  have h : val d s * (val x s - val x (free x d)) < y * val d s := by
    conv => lhs; rhs; unfold val
    conv => rhs; rhs; unfold val
    rw [← sum_sub_distrib,mul_sum,mul_sum]
    apply sum_lt_sum _ ⟨i,mem_univ _,strict i his hi⟩
    intro j _
    by_cases hs : s j
    · rcases (hd j).eq_or_lt with hz|hz
      · simp only [hs,free,← hz, true_and,decide_eq_true_eq,ite_true,mul_zero]
        apply mul_nonpos_of_nonneg_of_nonpos hv.le
        split <;> linarith
      exact (strict j hs hz).le
    rw [ite_eq_right hs, ite_eq_right hs, mul_zero, zero_sub]
    apply mul_nonpos_of_nonneg_of_nonpos hv.le
    simp only [free,decide_eq_true_eq,neg_nonpos]
    split
    next hh => exact hh.2.le
    · exact le_rfl
  exact h.ne (mul_comm _ _)

theorem improve (x d : Fin n → ℚ) (hd : ∀ i, 0 ≤ d i) (s : Mask n) (hv : 0 < val d s) :
    ∃ i m, (m = free x d ∨ ∃ t, 0 ≤ t ∧ m = above x d t) ∧
      0 < val d (anchor i m) ∧ merit (val x s) (val d s) ≤
        merit (val x (anchor i m)) (val d (anchor i m)) := by
  obtain ⟨i,his,hi,hx⟩ := pick_one x d hd s hv
  rcases le_total 0 (val x s) with hu|hu
  · let t := val x s / (2 * val d s)
    refine ⟨i,above x d t,Or.inr ⟨t,by unfold t; positivity,rfl⟩,charged hd hi _,?_⟩
    apply tangent hv (charged hd hi _) hu
    have he : t*(2*val d s) = val x s := div_mul_cancel₀ _ (by positivity)
    have hg := gain x d t s his
    dsimp only at hg
    linarith only [mul_le_mul_of_nonneg_left hg hv.le,congrArg (· * val d s) he,
      congrArg (· * val d (anchor i (above x d t))) he]
  refine ⟨i,free x d,Or.inl rfl,charged hd hi _,?_⟩
  rw [(free_val x d hi).1,(free_val x d hi).2]
  have hle : d i ≤ val d s := by
    simpa [val,his] using (single_le_sum (f := fun j => if s j then d j else 0)
      (fun j _ => by split; exact hd _; exact le_rfl) (mem_univ i))
  have hnn : 0 ≤ val x (free x d) := by
    apply sum_nonneg
    intro j _
    simp only [free,decide_eq_true_eq]
    split
    next h => exact h.2.le
    · exact le_rfl
  apply negative hv hi hu hle
  linarith only [hx, mul_le_mul_of_nonneg_left hle hnn]

end GraphRegularity.OneSide
