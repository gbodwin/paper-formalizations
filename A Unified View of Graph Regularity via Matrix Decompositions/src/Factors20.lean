import GraphRegularity.Spectrum
import Cost19
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Factors
variable {V : Type} [Fintype V]

def absMass (x : V → ℝ) := ∑ i, |x i|

theorem weighted {d : V → ℝ} (hd : ∀ i, 0 < d i) (x : V → ℝ) :
    absMass (fun i => Real.sqrt (d i) * x i)^2 ≤ mass d * ∑ i, x i ^ 2 := by
  unfold absMass mass
  simp_rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (d i)) (fun i => |x i|)
  simpa only [Real.sq_sqrt (hd _).le,sq_abs] using h

theorem products {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (Z : Vec (V × V)) (u : Vec V) (hu : ‖u‖ = 1) :
    absMass (fun i => Real.sqrt (d i) * u i) *
      absMass (fun j => Real.sqrt (d j) * ⟪u,col Z j⟫) ≤ mass d * ‖Z‖ := by
  have h := weighted hd (fun i => u i)
  rw [← EuclideanSpace.real_norm_sq_eq,hu,one_pow,mul_one] at h
  have g := weighted hd (fun j => ⟪u,col Z j⟫)
  have b : ∑ j, ⟪u,col Z j⟫ ^ 2 ≤ ‖Z‖^2 := by
    rw [← col_norm]
    apply sum_le_sum
    intro j _
    have ht := abs_real_inner_le_norm u (col Z j)
    rw [hu,one_mul] at ht
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
  apply le_of_sq_le_sq _ (mul_nonneg (mass_nn hd) (norm_nonneg _))
  rw [mul_pow]
  exact (mul_le_mul h (g.trans (mul_le_mul_of_nonneg_left b (mass_nn hd)))
    (sq_nonneg _) (mass_nn hd)).trans_eq (by ring)

theorem factorize (A : Mat V) {d : V → ℝ} {r : ℕ} {B : ℝ} (hp : Pseudo A d r B) :
    ∃ l ≤ r, ∃ u v : Fin l → V → ℝ,
    (∀ p, full d (output A d r) p = ∑ k, u k p.1 * v k p.2) ∧
    ∀ k, absMass (u k) * absMass (v k) ≤ B := by
  let Z := approx (input A d) (atom d) r
  obtain ⟨W,hw,hz⟩ := low_rank A hp.1 r
  let b := stdOrthonormalBasis ℝ W
  let U := fun k => (b k : Vec V)
  let w (j : V) : W := ⟨col Z j,hz j⟩
  have unit (k) : ‖U k‖ = 1 := by simp only [U,Submodule.norm_coe,b.orthonormal.1]
  refine ⟨_,hw,fun k i => Real.sqrt (d i) * U k i,
    fun k j => Real.sqrt (d j) * ⟪U k,col Z j⟫,?_,fun k => (products hp.1 Z _ (unit k)).trans hp.2⟩
  rintro ⟨i,j⟩
  have e : ∑ k, ⟪U k,col Z j⟫ * U k i = Z (i,j) := by
    let ev := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : V => ℝ) i).toLinearMap.comp W.subtype
    have a := congrArg ev (b.sum_repr' (w j))
    rw [map_sum] at a
    simp_rw [map_smul,smul_eq_mul] at a
    exact a
  have h : full d (output A d r) (i,j) = root d (i,j) * Z (i,j) := by
    change d i * d j * (Z (i,j) / root d (i,j)) = _
    rw [← show root d (i,j)^2 = d i * d j from root_sq hp.1 _]
    have := root_pos hp.1 (i,j)
    field_simp
  rw [h,← e,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [root,Real.sqrt_mul (hp.1 i).le]
  ring

end GraphRegularity.Factors
