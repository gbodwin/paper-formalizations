import GraphRegularity.Core
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity
variable {V : Type} [Fintype V]

def col (x : Vec (V × V)) (j : V) : Vec V := WithLp.toLp 2 fun i => x (i,j)

theorem col_norm (x : Vec (V × V)) :
    ∑ j, ‖col x j‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

theorem col_inner (x y : Vec (V × V)) :
    ∑ j, ⟪col x j,col y j⟫ = ⟪x,y⟫ := by
  simp_rw [PiLp.inner_apply]
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

theorem low_rank (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (r : ℕ) :
    ∃ W : Submodule ℝ (Vec V), Module.finrank ℝ W ≤ r ∧
      ∀ j, col (approx (input A d) (atom d) r) j ∈ W := by
  obtain ⟨C,c,hc⟩ := cuts A hd r
  let u : Fin r → Vec V := fun k => WithLp.toLp 2 fun i =>
    if (C k).1 i then Real.sqrt (d i) else 0
  refine ⟨Submodule.span ℝ (Set.range u), ?_, fun j => ?_⟩
  · simpa [Set.finrank] using (finrank_range_le_card (R := ℝ) u)
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun k => if (C k).2 j then c k * Real.sqrt (d j) else 0, ?_⟩
  apply PiLp.ext
  intro i
  let ev := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : V => ℝ) i
  have he := hc (i,j)
  rw [output, div_eq_iff (root_pos hd _).ne',sum_mul] at he
  change ev _ = (approx (input A d) (atom d) r).ofLp (i,j)
  rw [he,map_sum]
  apply sum_congr rfl
  intro k _
  cases h1 : (C k).1 i <;> cases h2 : (C k).2 j <;>
    simp [ev,u,inside,h1,h2,root,Real.sqrt_mul (hd i).le]
  ring

theorem col_bound (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (r : ℕ) :
    ∃ W : Submodule ℝ (Vec V), Module.finrank ℝ W ≤ r ∧
      ‖approx (input A d) (atom d) r‖ ^ 2 ≤
        ∑ j, ‖W.orthogonalProjectionOnto (col (input A d) j)‖ ^ 2 := by
  obtain ⟨W,hw,hy⟩ := low_rank A hd r
  refine ⟨W,hw,?_⟩
  let x := input A d
  let y := approx x (atom d) r
  have he : ⟪x,y⟫ = ‖y‖^2 := by
    have h : ⟪x - y,y⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
    rwa [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at h
  calc
    _ = 2 * ⟪x,y⟫ - ‖y‖ ^ 2 := by rw [he]; change ‖y‖^2 = _; ring
    _ ≤ _ := by
      rw [← col_inner,← col_norm y,mul_sum,← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      let v : W := ⟨col y j,hy j⟩
      have h := sq_nonneg ‖W.orthogonalProjectionOnto (col x j) - v‖
      rw [norm_sub_sq_real,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
        ← Submodule.norm_coe v] at h
      change 2 * ⟪col x j, (v : Vec V)⟫ - ‖(v : Vec V)‖ ^ 2 ≤
        ‖W.orthogonalProjectionOnto (col x j)‖ ^ 2
      linarith

-- Diagonalization of XXᵀ, specified by its quadratic form with multiplicity.
def GramSpectrum {I : Type} [Fintype I] (x : Vec (V × V))
    (u : OrthonormalBasis I ℝ (Vec V)) (σ : I → ℝ) : Prop :=
  ∀ z, ∑ j, ⟪col x j,z⟫ ^ 2 = ∑ i, σ i ^ 2 * ⟪u i,z⟫ ^ 2

variable {I : Type} [Fintype I] {u : OrthonormalBasis I ℝ (Vec V)} {σ : I → ℝ}

theorem trace_bound {x : Vec (V × V)} (h : GramSpectrum x u σ)
    (W : Submodule ℝ (Vec V)) (S : Finset I) (t : ℝ)
    (hin : ∀ i ∈ S, t ≤ σ i ^ 2) (hout : ∀ i ∉ S, σ i ^ 2 ≤ t) :
    (∑ j, ‖W.orthogonalProjectionOnto (col x j)‖ ^ 2) ≤
      (∑ i ∈ S, (σ i ^ 2 - t)) + Module.finrank ℝ W * t := by
  let b := stdOrthonormalBasis ℝ W
  let w : I → ℝ := fun i => ∑ k, ⟪u i,(b k : Vec V)⟫ ^ 2
  have hw (i : I) : w i ≤ 1 := by
    have he := b.sum_sq_inner_left (W.orthogonalProjectionOnto (u i))
    simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at he
    have hn := W.norm_orthogonalProjectionOnto_apply_le (u i)
    rw [u.orthonormal.1] at hn
    exact he.trans_le (by nlinarith [norm_nonneg (W.orthogonalProjectionOnto (u i))])
  have hsum : ∑ i, w i = Module.finrank ℝ W := by
    unfold w
    rw [sum_comm]
    simp_rw [u.sum_sq_inner_right,Submodule.norm_coe,b.orthonormal.1]
    simp
  have ht' : ∀ j, ‖W.orthogonalProjectionOnto (col x j)‖ ^ 2 =
      ∑ k, ⟪col x j,(b k : Vec V)⟫ ^ 2 := by
    intro j
    rw [← b.sum_sq_inner_left]
    simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  calc
    _ = ∑ i, σ i ^ 2 * w i := by
      simp_rw [ht']
      rw [sum_comm]
      unfold GramSpectrum at h
      simp_rw [h]
      rw [sum_comm]
      simp_rw [w,mul_sum]
    _ ≤ ∑ i, ((if i ∈ S then σ i ^ 2 - t else 0) + w i * t) := by
      apply sum_le_sum
      intro i _
      split
      next hi => nlinarith [mul_nonneg (sub_nonneg.mpr (hin i hi)) (sub_nonneg.mpr (hw i))]
      next hi =>
        have hn : 0 ≤ w i := sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right (hout i hi) hn]
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,hsum,← sum_filter]
      simp

theorem lemma9 (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i) (r : ℕ)
    (h : GramSpectrum (input A d) u σ)
    (S : Finset I) (t : ℝ) (ht : 0 ≤ t) (hc : r ≤ S.card ∨ t = 0)
    (hin : ∀ i ∈ S, t ≤ σ i ^ 2) (hout : ∀ i ∉ S, σ i ^ 2 ≤ t) :
    (∑ i ∈ range r, phi (input A d) (atom d) i ^ 2) ≤ ∑ i ∈ S, σ i ^ 2 := by
  rw [energy]
  obtain ⟨W,hw,he⟩ := col_bound A hd r
  apply (he.trans (trace_bound h W S t hin hout)).trans
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  rcases hc with hc|hc
  · have hh : (Module.finrank ℝ W : ℝ) ≤ S.card := by exact_mod_cast hw.trans hc
    linarith [mul_le_mul_of_nonneg_right hh ht]
  · simp [hc]

end GraphRegularity
