import GraphRegularity.Spectrum
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity
variable {V I : Type} [Fintype V] [Fintype I]
variable {u : OrthonormalBasis I ℝ (Vec V)} {σ : I → ℝ}

def EigenSystem (x : Vec (V × V)) (u : OrthonormalBasis I ℝ (Vec V)) (σ : I → ℝ) : Prop :=
  ∀ i j, ⟪col x j, u i⟫ = σ i * u i j

theorem gram_of_eigen {x : Vec (V × V)} (h : EigenSystem x u σ) :
    GramSpectrum x u σ := by
  intro z
  let c : I → ℝ := fun i => σ i * ⟪u i,z⟫
  let y : Vec V := ∑ i, c i • u i
  have hy (j : V) : ⟪col x j,z⟫ = y j := by
    let ev := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : V => ℝ) j
    change _ = ev (∑ i, c i • u i)
    rw [map_sum,← u.sum_repr' z,inner_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_right, h i j]
    change _ = c i * u i j
    unfold c
    ring
  simp_rw [hy]
  rw [← EuclideanSpace.real_norm_sq_eq,← u.sum_sq_inner_right]
  apply sum_congr rfl
  intro i _
  rw [show ⟪u i,y⟫ = c i from u.orthonormal.inner_right_fintype c i]
  exact mul_pow _ _ _

def absoluteRank (σ : I → ℝ) (ε : ℝ) := ∑ i ∈ univ.filter (fun i => ε < |σ i|), σ i ^ 2

theorem theorem15_absolute (A : Mat V) (hd : ∀ i, 0 < degree A i)
    (h : EigenSystem (input A (degree A)) u σ)
    {ε : ℝ} (hε : 0 ≤ ε) (r : ℕ) :
    Pseudo A (degree A) r (total A * Real.sqrt (absoluteRank σ ε + r * ε ^ 2)) := by
  let S := univ.filter (fun i => ε < |σ i|)
  have hin (i) (hi : i ∈ S) : ε^2 ≤ σ i ^ 2 := by
    rw [← sq_abs (σ i)]
    exact pow_le_pow_left₀ hε (mem_filter.mp hi).2.le 2
  have hout (i) (hi : i ∉ S) : σ i ^ 2 ≤ ε ^ 2 := by
    have hh : |σ i| ≤ ε := le_of_not_gt (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩))
    rw [← sq_abs (σ i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  obtain ⟨W,hw,he⟩ := col_bound A hd r
  have hb := he.trans (trace_bound (gram_of_eigen h) W S (ε ^ 2) hin hout)
  refine ⟨hd, ?_⟩
  rw [← mass_degree]
  apply mul_le_mul_of_nonneg_left _ (mass_nn hd)
  apply Real.le_sqrt_of_sq_le
  apply hb.trans
  apply add_le_add
  · exact sum_le_sum fun i _ => sub_le_self _ (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (sq_nonneg _)

-- The source's estimate λ² ≤ ε² for every eigenvalue λ ≤ ε fails even on one edge.
def edge2 : Mat Bool := fun p => if p.1 = p.2 then 0 else 1
def sign2 : Vec Bool := WithLp.toLp 2 fun i => if i then 1 else -1

theorem negative_mode :
    (∀ j, ⟪col (input edge2 (degree edge2)) j, sign2⟫ = (-1:ℝ) * sign2 j) ∧
    sign2 ≠ 0 ∧ (-1:ℝ) ≤ 1/2 ∧ (1/2:ℝ)^2 < (-1:ℝ)^2 := by
  refine ⟨?_,?_,by norm_num,by norm_num⟩
  · intro j
    cases j <;> norm_num [PiLp.inner_apply, col, input, sign2, edge2, root, degree,
      Fintype.sum_bool]
  · intro he
    have hh := congrArg (fun z : Vec Bool => z.ofLp true) he
    simp [sign2] at hh

end GraphRegularity
