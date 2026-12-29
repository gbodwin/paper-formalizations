import PublicGoods.Height
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
variable {d b m : ℕ}
abbrev Square (d : ℕ) (R : Type) := Matrix (Fin d) (Fin d) R

theorem abs_product {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,Int.natAbs_mul,ih]

theorem det_bound (A : Square d ℤ) (ha : ∀ i j, (A i j).natAbs ≤ 2^b) :
    A.det.natAbs ≤ 2^(d*d + b*d) := by
  have hp (σ : Equiv.Perm (Fin d)) :
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natAbs ≤ (2^b)^d := by
    simp only [Units.smul_def,smul_eq_mul,Int.natAbs_mul,Int.units_natAbs,one_mul,abs_product]
    simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun i => (A (σ i) i).natAbs)
      (g := fun _ => 2^b) fun i _ => ha (σ i) i)
  have hs : |A.det| ≤ (↑(Nat.factorial d * (2^b)^d : ℕ) : ℤ) := by
    rw [Matrix.det_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h (σ : Equiv.Perm (Fin d)) :
        |Equiv.Perm.sign σ • ∏ i, A (σ i) i| ≤ (↑((2^b)^d : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hp σ
    simpa [Fintype.card_perm] using
      Finset.sum_le_sum (s := Finset.univ) (fun σ _ => h σ)
  rw [← Int.natCast_natAbs] at hs
  have h0 : A.det.natAbs ≤ Nat.factorial d * (2^b)^d := by exact_mod_cast hs
  rw [pow_add,pow_mul,pow_mul]
  exact h0.trans (Nat.mul_le_mul_right _ ((Nat.factorial_le_pow d).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self : d < 2^d).le _)))

def denom (A : Square d ℚ) := ∏ i, ∏ j, (A i j).den
theorem denom_pos (A : Square d ℚ) : 0 < denom A :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem denom_dvd (A : Square d ℚ) (i j : Fin d) : (A i j).den ∣ denom A :=
  (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem denom_bound {A : Square d ℚ} (ha : ∀ i j, Small b (A i j)) :
    denom A ≤ 2^(b*d*d) := by
  rw [pow_mul,pow_mul]
  simpa [denom] using (Finset.prod_le_prod (s := Finset.univ) (f := fun i => ∏ j, (A i j).den)
    (g := fun _ => ∏ _ : Fin d, (2^b : ℕ)) (fun i _ =>
      Finset.prod_le_prod fun j _ => (ha i j).2))

def clearMat (A : Square d ℚ) (c : ℕ) : Square d ℤ :=
  Matrix.of fun i j => (A i j).num * (↑(c / (A i j).den) : ℤ)

theorem clear_det (A : Square d ℚ) (c : ℕ) (hc : denom A ∣ c) :
    ((clearMat A c).det : ℚ) = (c:ℚ)^d * A.det := by
  have he : (clearMat A c).map (fun x => (x:ℚ)) = (c:ℚ) • A := by
    ext i j
    have h : ((A i j).den : ℚ) * (↑(c / (A i j).den) : ℚ) = c := by
      exact_mod_cast Nat.mul_div_cancel' ((denom_dvd A i j).trans hc)
    simp only [clearMat,Matrix.map_apply,Matrix.of_apply,Int.cast_mul,Int.cast_natCast,
      Matrix.smul_apply,smul_eq_mul]
    have hn : ((A i j).den:ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
    have hq := (div_eq_iff hn).mp (Rat.num_div_den (A i j))
    rw [hq,mul_assoc,h,mul_comm]
  rw [Int.cast_det,he,Matrix.det_smul,Fintype.card_fin]

theorem clear_bound {A : Square d ℚ} (ha : ∀ i j, Small b (A i j))
    {c l : ℕ} (hc : c ≤ 2^l) :
    (clearMat A c).det.natAbs ≤ 2^(d*d + (b+l)*d) := by
  apply det_bound
  intro i j
  simp only [clearMat,Matrix.of_apply,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul (ha i j).1 ((Nat.div_le_self _ _).trans hc)

def Basic (m b : ℕ) (q : ℚ) :=
  ∃ d ≤ m, ∃ A B : Square d ℚ, (∀ i j, Small b (A i j)) ∧
    (∀ i j, Small b (B i j)) ∧ B.det ≠ 0 ∧ q = A.det / B.det

def width (m b : ℕ) := m*m + (b+(b*m*m+b*m*m))*m

theorem basic_width {q : ℚ} (h : Basic m b q) : Small (width m b) q := by
  obtain ⟨d,hd,A,B,ha,hb,hn,rfl⟩ := h
  let c := denom A * denom B
  have hc : c ≤ 2^(b*d*d + b*d*d) := by
    rw [pow_add]
    exact Nat.mul_le_mul (denom_bound ha) (denom_bound hb)
  have h0 : (c:ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (denom_pos A) (denom_pos B)).ne'
  have hA := clear_det A c (dvd_mul_right _ _)
  have hB := clear_det B c (dvd_mul_left _ _)
  have hp : (clearMat B c).det ≠ 0 := by
    intro e
    exact (mul_ne_zero (pow_ne_zero _ h0) hn) (by rw [← hB,e,Int.cast_zero])
  rw [← mul_div_mul_left _ _ (pow_ne_zero d h0),← hA,← hB]
  exact (Small.ratio (clear_bound ha hc) (clear_bound hb hc) hp).mono (by unfold width; gcongr)
end PublicGoods.Exact.Bits
