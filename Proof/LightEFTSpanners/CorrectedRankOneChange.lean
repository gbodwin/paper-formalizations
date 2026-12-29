import LightEFTSpanners.CorrectedNormalizedRows
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Signed integer row update. The associated rational matrix is
only used in the proof, and no matrix inversion is performed. -/
namespace LightEFTSpanners.StrictLP
open Matrix
variable {I J : Type} [Fintype I]

def alter (M : ℕ) (b x : I → ℤ) : I → ℤ :=
  ((M:ℤ)^2 + b ⬝ᵥ b) • x - (x ⬝ᵥ b) • b

theorem lift_alter (M : ℕ) (b x : I → ℤ) :
    liftQ (alter M b x) =
      ((M:ℚ)^2 + sq (liftQ b)) • liftQ x - (liftQ x ⬝ᵥ liftQ b) • liftQ b := by
  rw [alter,lift_sub,lift_mul,lift_mul,Int.cast_add,Int.cast_pow,Int.cast_natCast,
    sq,lift_dot,lift_dot]

theorem alter_back {a : J → I → ℤ} {M : ℕ} {b : I → ℤ} {z : I → ℚ}
    (hz : Strict (fun j => alter M b (a j)) z) : ∃ y, Strict a y := by
  refine ⟨((M:ℚ)^2 + sq (liftQ b)) • z - (liftQ b ⬝ᵥ z) • liftQ b,?_⟩
  intro j
  have h := hz j
  rw [lift_alter,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_comm (liftQ b ⬝ᵥ z)]
  exact h

variable [DecidableEq I]

def boost (M : ℕ) (b : I → ℚ) : Matrix I I ℚ :=
  1 + replicateCol Unit b * replicateRow Unit (((M:ℚ)^2)⁻¹ • b)

theorem boost_action (M : ℕ) (b z : I → ℚ) :
    boost M b *ᵥ z = z + ((b ⬝ᵥ z) / (M:ℚ)^2) • b := by
  rw [boost,add_mulVec,one_mulVec,← mulVec_mulVec,replicateRow_mulVec_eq_const,
    smul_dotProduct,smul_eq_mul]
  congr 1
  funext i
  simp [mulVec,dotProduct,div_eq_mul_inv]
  ring

theorem boost_det {M : ℕ} {b : I → ℚ} (hm : 0 < M) (hb : (M:ℚ)^2 ≤ sq b) :
    2 ≤ (boost M b).det := by
  rw [boost,det_one_add_replicateCol_mul_replicateRow,smul_dotProduct,smul_eq_mul,← sq,
    ← div_eq_inv_mul]
  linarith [(one_le_div (by positivity : (0:ℚ) < (M:ℚ)^2)).mpr hb]

theorem alter_front {a : J → I → ℤ} {M : ℕ} (hm : 0 < M) (b : I → ℤ)
    {z : I → ℚ} (hz : Strict a z) :
    Strict (fun j => alter M b (a j)) (boost M (liftQ b) *ᵥ z) := by
  intro j
  rw [lift_alter,boost_action,sub_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_add,
    dotProduct_add,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  have hp := sq_ge (liftQ b)
  apply lt_of_lt_of_eq (mul_pos (show 0 < (M:ℚ)^2 + sq (liftQ b) by positivity) (hz j))
  unfold sq
  field_simp
  ring

theorem boost_sq {M : ℕ} (hm : 0 < M) (b z : I → ℚ) :
    sq (boost M b *ᵥ z) = sq z +
      (2 * (M:ℚ)^2 + sq b) * (b ⬝ᵥ z)^2 / (M:ℚ)^4 := by
  rw [boost_action,sq,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_comm z b]
  simp only [smul_eq_mul,sq]
  field_simp
  ring

def gridSize (I : Type) [Fintype I] := 8 * Fintype.card I * Fintype.card I
def growth (I : Type) [Fintype I] : ℚ := 1 + 1/(4 * (Fintype.card I:ℚ))

omit [DecidableEq I] in
theorem gridSize_pos [Nonempty I] : 0 < gridSize I := by unfold gridSize; positivity

theorem boost_arith {d m p s v : ℚ} (hd : 1 ≤ d) (hm : m = 8*d*d)
    (hb : s ≤ d*m^2) (ht : p^2 ≤ 4*d*v) (hv : 0 ≤ v) :
    v + (2*m^2+s)*p^2/m^4 ≤ (1+1/(4*d))*v := by
  have hd' : 0 < d := by linarith
  have hm' : 0 < m := by rw [hm]; positivity
  have h1 : 2*m^2+s ≤ 3*d*m^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg m)]
  have h2 := mul_le_mul h1 ht (sq_nonneg _) (by positivity)
  calc
    _ ≤ v + 3*d*m^2*(4*d*v)/m^4 := by gcongr
    _ ≤ _ := by
      rw [hm]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hv, mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg hd'.le hv)]

theorem boost_small [Nonempty I] {b : I → ℤ} {z : I → ℚ}
    (hb : ∀ i, |b i| ≤ (gridSize I:ℤ))
    (ht : (liftQ b ⬝ᵥ z)^2 ≤ 4 * Fintype.card I * sq z) :
    sq (boost (gridSize I) (liftQ b) *ᵥ z) ≤ growth I * sq z := by
  rw [boost_sq gridSize_pos]
  apply boost_arith (by exact_mod_cast Fintype.card_pos (α:=I))
    (by simp [gridSize]) _ ht (sq_ge _)
  apply sq_le
  intro i
  unfold liftQ
  exact_mod_cast hb i

end LightEFTSpanners.StrictLP
