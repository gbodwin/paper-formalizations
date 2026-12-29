import GraphRegularity.Consequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity
variable {V L : Type} [Fintype V] [Fintype L]

def cell (f : V → L) (b : L × L) :=
  univ.filter fun p : V × V => (f p.1,f p.2) = b

def weight (d : V → ℝ) (f : V → L) (b : L × L) :=
  ∑ p ∈ cell f b, root d p ^ 2

def density (A : Mat V) (d : V → ℝ) (f : V → L) (b : L × L) :=
  (∑ p ∈ cell f b, A p) / weight d f b

-- K is the density bound C w*(E) / mass², before dividing the densities by K.
def Upper (A : Mat V) (d : V → ℝ) (m : ℕ) (p K : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L], Fintype.card L ≤ m → ∀ f : V → L,
    ∑ b, weight d f b * (|density A d f b| / K) ^ p ≤ mass d ^ 2

def UpperInf (A : Mat V) (d : V → ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L], Fintype.card L ≤ m → ∀ f : V → L,
    ∀ b, |density A d f b| ≤ K

variable (A : Mat V) {d : V → ℝ}

theorem total_weight (hd : ∀ v, 0 < d v) (f : V → L) :
    ∑ b, weight d f b = mass d ^ 2 := by
  unfold weight cell
  rw [sum_fiberwise, root_sum hd]

omit [Fintype L] in
theorem weight_nonneg (d : V → ℝ) (f : V → L) (b : L × L) : 0 ≤ weight d f b :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem projection_bound (r : ℕ) (hd : ∀ v, 0 < d v)
    (f : V → L) (hf : ∀ p q : V × V, f p.1 = f q.1 → f p.2 = f q.2 →
      output A d r p = output A d r q) :
    ‖approx (input A d) (atom d) r‖ ^ 2 ≤
      ∑ b, weight d f b * density A d f b ^ 2 := by
  let y := approx (input A d) (atom d) r
  let H := output A d r
  have hy : ⟪input A d, y⟫ = ‖y‖ ^ 2 := by
    have hh : ⟪input A d - y,y⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
    rwa [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at hh
  have he : ‖y‖ ^ 2 = ∑ p, (2 * A p * H p - root d p ^ 2 * H p ^ 2) := by
    calc
      _ = 2 * ⟪input A d,y⟫ - ‖y‖^2 := by rw [hy]; ring
      _ = _ := by
        rw [PiLp.inner_apply,EuclideanSpace.real_norm_sq_eq,mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro p _
        rw [Real.inner_apply]
        change 2 * (A p / root d p * y p) - y p ^ 2 =
          2 * A p * (y p / root d p) - root d p ^ 2 * (y p / root d p) ^ 2
        have hp := root_pos hd p
        field_simp
  change ‖y‖ ^ 2 ≤ _
  rw [he, ← sum_fiberwise univ (fun p : V × V => (f p.1,f p.2))]
  apply sum_le_sum
  intro b _
  change ∑ p ∈ cell f b, _ ≤ _
  by_cases hn : (cell f b).Nonempty
  · obtain ⟨q,hq⟩ := hn
    have hw : 0 < weight d f b :=
      sum_pos (fun p _ => pow_pos (root_pos hd p) 2) ⟨q,hq⟩
    have hh (p) (hp : p ∈ cell f b) : H p = H q := by
      have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      exact hf p q (congrArg Prod.fst e) (congrArg Prod.snd e)
    have hdens : density A d f b * weight d f b = ∑ p ∈ cell f b, A p :=
      div_mul_cancel₀ _ hw.ne'
    calc
      _ = ∑ p ∈ cell f b, (2 * A p * H q - root d p ^ 2 * H q ^ 2) :=
        sum_congr rfl fun p hp => by rw [hh p hp]
      _ = 2 * (∑ p ∈ cell f b, A p) * H q - weight d f b * H q ^ 2 := by
        rw [sum_sub_distrib,← sum_mul,← mul_sum,← sum_mul]; rfl
      _ ≤ _ := by
        rw [← hdens]
        nlinarith only [mul_nonneg hw.le (sq_nonneg (H q - density A d f b))]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact mul_nonneg (weight_nonneg _ _ _) (sq_nonneg _)

theorem theorem13 {r m : ℕ} {p K : ℝ} (hd : ∀ v, 0 < d v)
    (hr : 4^r ≤ m) (hp : 2 ≤ p) (hK : 0 < K) (h : Upper A d m p K) :
    Pseudo A d r (2 * K * mass d ^ 2) := by
  obtain ⟨C,c,hc⟩ := cuts A hd r
  obtain ⟨f,hf⟩ := refinement C c hc
  have hu := h (Label r) (by rw [label_card]; exact hr) f
  have hb : ‖approx (input A d) (atom d) r‖ ^ 2 ≤ (2 * K * mass d) ^ 2 := by
    apply (projection_bound A r hd f hf).trans
    calc
      _ ≤ ∑ b, (weight d f b + weight d f b * (|density A d f b| / K)^p) * K^2 := by
        apply sum_le_sum
        intro b _
        let z := |density A d f b| / K
        have hz : 0 ≤ z := div_nonneg (abs_nonneg _) hK.le
        have hsq : z^2 ≤ 1 + z^p := by
          rcases le_total 1 z with hz'|hz'
          · rw [← Real.rpow_two]
            exact (Real.rpow_le_rpow_of_exponent_le hz' hp).trans (le_add_of_nonneg_left zero_le_one)
          · have hp' := Real.rpow_nonneg hz p
            nlinarith
        have he : density A d f b ^ 2 = z ^ 2 * K ^ 2 := by
          rw [← mul_pow, show z * K = _ from div_mul_cancel₀ _ hK.ne',sq_abs]
        rw [he,← mul_assoc,← mul_one_add]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (weight_nonneg _ _ _)) (sq_nonneg K)
      _ ≤ _ := by
        rw [← sum_mul,sum_add_distrib,total_weight hd]
        apply (mul_le_mul_of_nonneg_right (add_le_add_right hu _) (sq_nonneg K)).trans
        nlinarith only [sq_nonneg (K * mass d)]
  have hm := mass_nn hd
  refine ⟨hd, le_trans (mul_le_mul_of_nonneg_left (le_of_sq_le_sq hb (by positivity)) hm) ?_⟩
  exact le_of_eq (by ring)

theorem upperInf_to_two {m : ℕ} {K : ℝ} (hd : ∀ v, 0 < d v) (hK : 0 < K)
    (h : UpperInf A d m K) : Upper A d m 2 K := by
  intro L inst hm f
  rw [← total_weight hd f]
  apply sum_le_sum
  intro b _
  rw [Real.rpow_two]
  apply mul_le_of_le_one_right (weight_nonneg _ _ _)
  have hu := (div_le_one hK).mpr (h L hm f b)
  nlinarith [div_nonneg (abs_nonneg (density A d f b)) hK.le]

end GraphRegularity
