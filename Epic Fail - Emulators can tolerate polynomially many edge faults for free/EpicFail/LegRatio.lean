import EpicFail.LongLegs
noncomputable section
namespace EpicFail.LongLegs

/-- Exact mean after cancelling the common factor 2q². -/
def mean {U : Type} (H : Edges U) [Fintype U] : ℝ := 2*(H.card : ℝ)/Fintype.card U

theorem mean_bounds {q r : ℝ} (pos : 0 < q) (lo : q ≤ 16*r) (hi : 8*r ≤ q) :
    q/16 ≤ (q^2+128*r^2)/(q+128*r) ∧ (q^2+128*r^2)/(q+128*r) ≤ q/4 := by
  have rp : 0 < r := by linarith
  have den : 0 < q+128*r := by positivity
  rw [le_div_iff₀ den,div_le_iff₀ den]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right lo rp.le]
  · nlinarith [mul_le_mul_of_nonneg_right hi rp.le,mul_le_mul_of_nonneg_right lo pos.le]

/-- The finite lower bound is at least 2^m/(8q²) times d^(m-1). -/
theorem ratio {q d p : ℝ} {m : ℕ} (pos : 0 < q) (hd : 0 < d) (small : d ≤ q/4)
    (len : 0 < m) (many : (q/2)^m ≤ 2*q^3*p) :
    2^m/(8*q^2) ≤ p/d^(m-1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2^m*(q/4)^(m-1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le small _) (by positivity)
    _ = (q/2)^m * (4/q) := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero len.ne'
      rw [Nat.succ_sub_one,pow_succ (2:ℝ),mul_comm ((2:ℝ)^n),mul_assoc,← mul_pow,show (2:ℝ)*(q/4) = q/2 by ring,pow_succ]
      field_simp; norm_num
    _ ≤ 2*q^3*p*(4/q) := mul_le_mul_of_nonneg_right many (by positivity)
    _ = _ := by field_simp; ring

theorem cubic (m : ℕ) (hm : 10 ≤ m) : m^3 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2:ℕ)]
    have a := Nat.mul_le_mul_right (m^2) hm
    have b := Nat.mul_le_mul_right m hm
    nlinarith

theorem escape {A : ℝ} (ha : 0 ≤ A) {q : ℕ} (hq : 20 ≤ q)
    (large : 72*A < (↑(q/2 : ℕ) : ℝ)) :
    A < (2:ℝ)^(q/2)/(8*(q:ℝ)^2) := by
  let m := q/2
  have hm : 10 ≤ m := by unfold m; omega
  have tq : (q:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast (show q ≤ 3*m by unfold m; omega)
  have hp : 0 < q := by omega
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ A*(8*(3*(m:ℝ))^2) := by gcongr
    _ = 72*A*(m:ℝ)^2 := by ring
    _ < (m:ℝ)*(m:ℝ)^2 := mul_lt_mul_of_pos_right large (by positivity)
    _ = (m:ℝ)^3 := by ring
    _ ≤ (2:ℝ)^m := by exact_mod_cast cubic m hm

end EpicFail.LongLegs
