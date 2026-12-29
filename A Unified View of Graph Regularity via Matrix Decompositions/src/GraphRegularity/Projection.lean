import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace GraphRegularity

abbrev Vec (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι
variable {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ]
variable (x : Vec ι) (a : κ → Vec ι)

def score (z u : Vec ι) : ℝ := |⟪z,u⟫| / ‖u‖

def best (z : Vec ι) : κ :=
  (univ.exists_max_image (fun k => score z (a k)) univ_nonempty).choose

def stage : ℕ → Submodule ℝ (Vec ι)
  | 0 => ⊥
  | i + 1 =>
    let U := stage i
    U ⊔ Submodule.span ℝ {a (best a (x - U.starProjection x))}

def approx (i : ℕ) := (stage x a i).starProjection x
def pick (i : ℕ) := best a (x - approx x a i)
def phi (i : ℕ) := ‖approx x a (i+1) - approx x a i‖

theorem grow (i : ℕ) : stage x a (i+1) =
    stage x a i ⊔ Submodule.span ℝ {a (pick x a i)} := by
  rw [stage]
  rfl

theorem nested : Monotone (stage x a) :=
  monotone_nat_of_le_succ fun i => by rw [grow]; exact le_sup_left

theorem selected_mem (i : ℕ) : a (pick x a i) ∈ stage x a (i+1) := by
  rw [grow]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

theorem expansion (i : ℕ) : ∃ c : Fin i → ℝ,
    ∑ k, c k • a (pick x a k.val) = approx x a i := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  let U := Submodule.span ℝ (Set.range (fun k : Fin i => a (pick x a k.val)))
  have h : ∀ j ≤ i, stage x a j ≤ U := by
    intro j
    induction j with
    | zero => simp [stage]
    | succ j ih =>
      intro hj
      rw [grow]
      apply sup_le (ih (by omega))
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span ⟨⟨j,hj⟩, rfl⟩))
  exact h i le_rfl ((stage x a i).starProjection_apply_mem x)

theorem ortho {i j : ℕ} (h : i ≤ j) (v : Vec ι) (hv : v ∈ stage x a i) :
    ⟪approx x a j - approx x a i, v⟫ = 0 := by
  have p := Submodule.starProjection_inner_eq_zero x v hv
  have q := Submodule.starProjection_inner_eq_zero x v (nested x a h hv)
  rw [inner_sub_left] at p q ⊢
  unfold approx
  exact sub_eq_zero.mpr ((sub_eq_zero.mp q).symm.trans (sub_eq_zero.mp p))

theorem orthogonal_steps {i j : ℕ} (h : i < j) :
    ⟪approx x a (j+1) - approx x a j, approx x a (i+1) - approx x a i⟫ = 0 := by
  apply ortho x a (Nat.le_succ _)
  exact (stage x a j).sub_mem
    (nested x a h ((stage x a (i+1)).starProjection_apply_mem x))
    (nested x a h.le ((stage x a i).starProjection_apply_mem x))

theorem gap {i j : ℕ} (h : i ≤ j) :
    ‖approx x a j - approx x a i‖^2 = ‖approx x a j‖^2 - ‖approx x a i‖^2 := by
  have z := ortho x a h _ ((stage x a i).starProjection_apply_mem x)
  change ⟪_, approx x a i⟫ = 0 at z
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at z
  rw [norm_sub_sq_real]
  linarith

theorem energy (r : ℕ) :
    ∑ i ∈ range r, phi x a i ^ 2 = ‖approx x a r‖ ^ 2 := by
  induction r with
  | zero => simp [approx, stage]
  | succ r ih =>
    rw [sum_range_succ, ih, phi, gap x a (Nat.le_succ _)]
    ring

theorem energy_mono : Monotone fun i => ‖approx x a i‖ ^ 2 := by
  intro i j h
  exact sub_nonneg.mp ((gap x a h) ▸ sq_nonneg (‖approx x a j - approx x a i‖))

theorem residual (i : ℕ) (k : κ) :
    |⟪x - approx x a i, a k⟫| ≤ phi x a i * ‖a k‖ := by
  have hm : score (x - approx x a i) (a k) ≤
      score (x - approx x a i) (a (pick x a i)) :=
    (univ.exists_max_image (fun t => score (x - approx x a i) (a t))
      univ_nonempty).choose_spec.2 k (mem_univ _)
  have hp : score (x - approx x a i) (a (pick x a i)) ≤ phi x a i := by
    let v := a (pick x a i)
    by_cases h : v = 0
    · change score _ v ≤ _
      simp [score, h, phi]
    apply (div_le_iff₀ (norm_pos_iff.mpr h)).mpr
    have h0 : ⟪x - approx x a (i+1), v⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (selected_mem x a i)
    rw [inner_sub_left] at h0
    change |⟪x - approx x a i, v⟫| ≤ _
    rw [inner_sub_left, sub_eq_zero.mp h0, ← inner_sub_left]
    exact abs_real_inner_le_norm _ _
  by_cases h : a k = 0
  · simp [h]
  exact (div_le_iff₀ (norm_pos_iff.mpr h)).mp (hm.trans hp)

theorem small_step (r : ℕ) (hr : 0 < r) :
    ∃ i < r, phi x a i * Real.sqrt r ≤ ‖approx x a r‖ := by
  obtain ⟨i, hi, hi'⟩ := exists_le_of_sum_le
    (s := range r) (f := fun k => phi x a k ^ 2 * r)
    (g := fun _ => ‖approx x a r‖ ^ 2) (nonempty_range_iff.mpr hr.ne') (by
      rw [← sum_mul, energy, sum_const, card_range, nsmul_eq_mul, mul_comm])
  refine ⟨i, mem_range.mp hi, ?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hi'

end GraphRegularity
