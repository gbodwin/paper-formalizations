import Frame
noncomputable section
namespace Sharp
open Notes Spectral Finset Module
open scoped Classical InnerProductSpace

theorem weighted {d k : ℕ} (x : ℕ → ℝ) (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (w : Fin d → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hs : ∑ i, w i ≤ k) :
    ∑ i, w i * x i ≤ ∑ j ∈ range k, x j := by
  let y (i : ℕ) := max (x i - x k) 0
  have hu : ∑ i, w i * (x i - x k) ≤ ∑ j ∈ range k, (x j - x k) := by
    calc
      _ ≤ ∑ i : Fin d, y i := sum_le_sum fun i _ => by
        by_cases h : x i - x k ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (hw i).1 h).trans (le_max_right _ _)
        exact (mul_le_of_le_one_left (le_of_not_ge h) (hw i).2).trans (le_max_left _ _)
      _ = ∑ i ∈ range d, y i := Fin.sum_univ_eq_sum_range y d
      _ ≤ ∑ i ∈ range (k+d), y i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => le_max_right _ _
      _ = ∑ i ∈ range k, (x i - x k) := by
        rw [sum_range_add, sum_eq_zero (s := range d) (f := fun i => y (k+i))
          (fun i _ => max_eq_right (sub_nonpos.mpr (hx (by omega)))),add_zero]
        exact sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr (hx (mem_range.mp hi).le))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul] at hu
  linarith [mul_le_mul_of_nonneg_right hs (hn k)]

variable {V W : Type*} [Fintype V] [Fintype W]

def energy (A : Mat V W) (i : ℕ) := A.toEuclideanLin.singularValues i ^ 2
theorem decreasing (A : Mat V W) : Antitone (energy A) :=
  fun _ _ h => pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
    (LinearMap.singularValues_antitone _ h) _

theorem mass (A : Mat V W) (x : E W) :
    let T := A.toEuclideanLin
    let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace
    ‖T x‖ ^ 2 = ∑ j, ⟪b j,x⟫_ℝ ^ 2 * energy A j := by
  intro T b
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← b.sum_inner_mul_inner]
  apply sum_congr rfl
  intro j _
  rw [real_inner_comm x,LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_left]
  change _ * ⟪(T.adjoint.comp T) (b j),x⟫_ℝ = _
  rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace j,
      ← T.sq_singularValues_fin finrank_euclideanSpace j,real_inner_smul_left]
  unfold energy
  change _ = _ * T.singularValues j ^ 2
  have reduce (z : ℝ) : (RCLike.ofReal z : ℝ) = z := rfl
  simp only [reduce,real_inner_comm x]
  unfold b
  ring

theorem cap (A : Mat V W) (K : Submodule ℝ (E W)) {k : ℕ} (hk : finrank ℝ K ≤ k) :
    ∑ i, ‖A.toEuclideanLin (frame K i)‖ ^ 2 ≤ ∑ j ∈ range k, energy A j := by
  let T := A.toEuclideanLin
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace
  let w (j : Fin (Fintype.card W)) := ∑ i, ⟪b j,frame K i⟫_ℝ ^ 2
  have hw (j) : w j ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
    have h := (frame_on K).sum_inner_products_le (s := univ) (b j)
    simpa only [w,b.orthonormal.norm_eq_one,one_pow,Real.norm_eq_abs,sq_abs,
      real_inner_comm (b j)] using h
  have hs : ∑ j, w j ≤ k := by
    have h (x : E W) : ∑ j, ⟪b j,x⟫_ℝ ^ 2 = ‖x‖^2 := by
      simpa only [real_inner_comm x,← pow_two,real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner x x
    unfold w
    rw [sum_comm]
    simp only [h,(frame_on K).norm_eq_one,one_pow,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    exact_mod_cast hk
  simp_rw [mass A]
  rw [sum_comm]
  convert weighted (energy A) (decreasing A) (fun _ => sq_nonneg _) w hw hs using 1
  exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm

theorem identity (k : ℕ) (A : Mat V W) : topRank k A = top k A := by
  refine le_antisymm ?_ (spectral_test k A)
  refine csSup_le ⟨_,Geometry.zero_mem _ _ _ _⟩ ?_
  rintro _ ⟨Q,hk,hp,rfl⟩
  exact Real.sqrt_le_sqrt ((test_upper Q A hp _ le_rfl).trans
    (cap A _ ((orthodim Q).le.trans hk)))

end Sharp
