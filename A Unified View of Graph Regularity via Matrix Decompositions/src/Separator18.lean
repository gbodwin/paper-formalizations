import Truncate18

noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Learn
open Oracle
variable {V : Type} [Fintype V]

def diag (A : Mat V) (z : V → ℝ) (i : V) := mu A i + z i + unif V i

theorem diag_prop [Nonempty V] {A : Mat V} (hu : Prob (mu A))
    {z : V → ℝ} (hz : Prob z) :
    (∀ i, 0 < diag A z i) ∧ mass (diag A z) = 3 := by
  refine ⟨fun i => add_pos_of_nonneg_of_pos (add_nonneg (hu.1 _) (hz.1 _)) ?_,?_⟩
  · have h : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    exact div_pos one_pos h
  · have he : mass (diag A z) = mass (mu A) + mass z + mass (unif V) := by
      simp [mass,diag,sum_add_distrib]
    rw [he,hu.2,hz.2,unif_prob.2]
    norm_num

theorem inner_formula {D : V → ℝ} (hd : ∀ i, 0 < D i) (Y : Mat V) (w : Vec (V × V)) :
    2 * ⟪input Y D,w⟫ = value Y (decode D w) := by
  rw [PiLp.inner_apply,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Real.inner_apply]
  change 2 * ((Y e / root D e) * w e) = 2 * Y e * (w e / root D e)
  have he := root_pos hd e
  field_simp

theorem lower [Nonempty V] {A : Mat V} (hu : Prob (mu A)) {z : V → ℝ}
    (hz : Prob z) (w : Vec (V × V)) :
    ev z (col (mu A) (decode (diag A z) w)) ≤ ‖w‖^2 := by
  have hd := (diag_prop hu hz).1
  rw [express,EuclideanSpace.real_norm_sq_eq]
  apply sum_le_sum
  intro e _
  apply le_trans (b := diag A z e.1 * diag A z e.2 * decode (diag A z) w e ^ 2)
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hu' := (unif_prob (V := V)).1
    exact mul_le_mul
      (le_trans (le_add_of_nonneg_right (hz.1 _)) (le_add_of_nonneg_right (hu' _)))
      (le_trans (le_add_of_nonneg_left (hu.1 _)) (le_add_of_nonneg_right (hu' _)))
      (hz.1 _) (hd _).le
  · change _ ≤ w e^2
    rw [decode,div_pow,← root_sq hd e,mul_div_cancel₀ _ (pow_pos (root_pos hd e) 2).ne']

variable (A : Mat V) (τ : ℝ) (find : Mat V → Cut V) (r : ℕ)

def test (z : V → ℝ) := walk A (diag A z) τ find r
def pass (z : V → ℝ) := |reading A (diag A z) find (test A τ find r z)| ≤ 2*τ
def reward (z : V → ℝ) := col (mu A) (decode (diag A z) (test A τ find r z))

theorem small [Nonempty V] (hu : Prob (mu A)) (ht : 0 < τ)
    {z : V → ℝ} (hz : Prob z) (j : V) :
    0 ≤ reward A τ find r z j ∧ reward A τ find r z j ≤ ((r:ℝ)*τ)^2 := by
  obtain ⟨hd,hm⟩ := diag_prop hu hz
  have hm' : 0 < mass (diag A z) := by rw [hm]; norm_num
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hu.1 _) (sq_nonneg _)
  apply le_trans (b := ∑ i, mu A i * ((r:ℝ)*τ)^2)
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hu.1 _)
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ (r:ℝ)*τ by positivity),test,short A _ τ find hd r (i,j)]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _ : Fin r, τ)
    · apply sum_le_sum
      intro k _
      split
      · have he := term_bound A _ τ find hm' ht k.val
        rw [hm] at he
        linarith only [he,ht]
      · simpa using ht.le
    · simp
  rw [← sum_mul,show ∑ i, mu A i = 1 from hu.2,one_mul]

theorem separation [Nonempty V] (hu : Prob (mu A)) (ht : 0 < τ)
    {p z : V → ℝ} (hz : Prob z) {B L : ℝ}
    {Y : Mat V} (near : ∀ C, |rect (A-Y) C| ≤ τ)
    (control : ∀ F, value Y F ≤ L * B^2 + ev p (col (mu A) F))
    (room : 18 * L * B^2 ≤ r * τ^2) (h : ¬ pass A τ find r z) :
    (r:ℝ) * τ^2 / 18 ≤ ev p (reward A τ find r z) - ev z (reward A τ find r z) := by
  obtain ⟨hd,hm⟩ := diag_prop hu hz
  have hm' : 0 < mass (diag A z) := by rw [hm]; norm_num
  have he : raw (diag A z) (input Y (diag A z)) = Y := by
    funext e
    exact div_mul_cancel₀ _ (root_pos hd e).ne'
  have hn (C) : |rect (A - raw (diag A z) (input Y (diag A z))) C| ≤ τ := by
    rw [he]
    exact near C
  have e := potential A _ τ find hd hm' ht hn r (lt_of_not_ge h)
  rw [hm,norm_sub_sq_real,inner_formula hd] at e
  unfold reward test
  linarith only [e,control (decode (diag A z) (walk A (diag A z) τ find r)),
    lower hu hz (walk A (diag A z) τ find r),room]

end GraphRegularity.Learn
