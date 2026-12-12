import LightEFTSpanners.CorrectedRescalingLoop

/-! A polynomial iteration cap from the growth of a determinant.
A small simplex of strict points suffices. Its vertices are witnesses
for completeness and are never supplied to the solver. -/
namespace LightEFTSpanners.StrictLP
open Matrix Finset Equiv
variable {I : Type} [Fintype I]

theorem sum_square_bound (f : I → ℚ) {B : ℚ} (h : ∀ i, (f i)^2 ≤ B) :
    (∑ i, f i)^2 ≤ (Fintype.card I:ℚ)^2 * B := by
  have hh : ∑ i, (f i)^2 ≤ (Fintype.card I:ℚ)*B := by
    simpa using (sum_le_sum (s:=univ) fun i _ => h i)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℚ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  rw [pow_two (Fintype.card I:ℚ),mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem growth_bound [Nonempty I] : growth I ^ Fintype.card I ≤ 2 := by
  let d : ℚ := Fintype.card I
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hp : 0 < d := by linarith
  let t := 1/(4*d)
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hl : 1/2 ≤ (1-t)^Fintype.card I := by
    have hb := one_add_mul_le_pow (show -2 ≤ -t by linarith) (Fintype.card I)
    rw [← sub_eq_add_neg] at hb
    have he : d*t = 1/4 := by unfold t; field_simp
    change 1 + d * -t ≤ _ at hb
    linarith
  have hc : ((1-t)*(1+t))^Fintype.card I ≤ (1:ℚ)^Fintype.card I :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith) _
  rw [mul_pow,one_pow] at hc
  change (1+t)^Fintype.card I ≤ _
  linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (1+t)^Fintype.card I by positivity)]

theorem factorial_bound (d : ℕ) : (d.factorial:ℚ)^2 ≤ 2^(2*d*d) := by
  have h : d.factorial ≤ (2^d)^d := (Nat.factorial_le_pow d).trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [show 2*d*d = d*d*2 by ring,pow_mul,pow_mul]
  exact_mod_cast Nat.pow_le_pow_left h 2

variable [DecidableEq I]

theorem det_bound {P : Matrix I I ℚ} {B : ℚ} (h : ∀ i j, (P i j)^2 ≤ B) :
    P.det^2 ≤ ((Fintype.card I).factorial:ℚ)^2 * B^(Fintype.card I) := by
  rw [Matrix.det_apply,← Fintype.card_perm]
  apply sum_square_bound
  intro σ
  have hh : (∏ i, P (σ i) i)^2 ≤ B^Fintype.card I := by
    rw [← prod_pow]
    simpa using (prod_le_prod₀ (s:=univ) (fun i _ => sq_nonneg (P (σ i) i)) (fun i _ => h (σ i) i))
  rcases Int.units_eq_one_or (Perm.sign σ) with he|he <;> simpa [he] using hh

def Simplex {J : Type} (a : J → I → ℤ) (L : ℕ) : Prop :=
  ∃ z, Strict a z ∧ sq z ≤ 2^L ∧
    ∀ j, Strict a (z + Pi.single j 1) ∧ sq (z + Pi.single j 1) ≤ 2^L

theorem entry_bound {J : Type} {a : J → I → ℤ} {L N : ℕ} {P : Matrix I I ℚ}
    (ha : Simplex a L) (hp : ∀ z, Strict a z → sq (P *ᵥ z) ≤ growth I ^ N * sq z) :
    ∀ i j, (P i j)^2 ≤ 2^(2+L) * growth I ^ N := by
  obtain ⟨z,hz,hs,hj⟩ := ha
  intro i j
  have hbound (x) (hx : Strict a x) (hb : sq x ≤ 2^L) :
      ((P *ᵥ x) i)^2 ≤ growth I ^ N * 2^L :=
    (part_sq _ _).trans ((hp x hx).trans (mul_le_mul_of_nonneg_left hb (pow_nonneg growth_pos.le _)))
  have h := hbound (z + Pi.single j 1) (hj j).1 (hj j).2
  rw [mulVec_add,mulVec_single_one,Pi.add_apply,Matrix.col_apply] at h
  rw [pow_add]
  linear_combination 2 * h + 2 * hbound z hz hs + sq_nonneg (2 * ((P *ᵥ z) i) + P i j)

def limit (d L : ℕ) := 2*d*d+(2+L)*d+1

theorem impossible [Nonempty I] {L N : ℕ} (hn : N = limit (Fintype.card I) L)
    {P : Matrix I I ℚ} (hp : 2^N ≤ P.det)
    (he : ∀ i j, (P i j)^2 ≤ 2^(2+L) * growth I ^ N) : False := by
  let d := Fintype.card I
  have hb := det_bound he
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm N,pow_mul (growth I),← mul_assoc] at hb
  have hh : (2:ℚ)^N * 2^N ≤ 2^(2*d*d+(2+L)*d) * 2^N := by
    rw [← pow_two,pow_add]
    have hg := growth_pos (I:=I)
    exact ((pow_le_pow_left₀ (by positivity) hp 2).trans hb).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (factorial_bound d) (by positivity))
        (pow_le_pow_left₀ (by positivity) growth_bound _) (by positivity) (by positivity))
  have hl := le_of_mul_le_mul_right hh (by positivity)
  have hn' : 2*d*d+(2+L)*d < N := by rw [hn]; exact Nat.lt_succ_self _
  exact (not_lt_of_ge hl) (pow_lt_pow_right₀ (by norm_num) hn')

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J] [Nonempty I]

theorem loop_complete {a : J → I → ℤ} {L : ℕ} (ha : Simplex a L) (is : List I) (js : List J) :
    loop is js (limit (Fintype.card I) L) a = true := by
  by_contra! h
  have hs : ∃ z, Strict a z := by obtain ⟨z,hz,_⟩ := ha; exact ⟨z,hz⟩
  obtain ⟨P,hp,hg⟩ := loop_failure (Bool.eq_false_iff.mpr h) hs
  exact impossible (L:=L) rfl hp (entry_bound ha hg)

end LightEFTSpanners.StrictLP
