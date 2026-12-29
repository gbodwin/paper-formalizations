import Spanning.Paint
import Spanning.ScalePoly
import Review87.Average
import Mathlib.Analysis.Real.Sqrt

namespace Spanning.Review87
open Real Finset Scales Color
variable {n : ℕ} {D C : ℝ}

theorem handshake (I : Input n) :
    ∑ v, (deg I.graph v : ℝ) = 2 * (I.graph.card : ℝ) := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (Scan.average_input I)
  simpa [Scan.volume] using h

theorem graph_average (hn : 1 ≤ n) (I : Input n) (c ℓ : ℝ)
    (hc : 0 ≤ c) (hp : 0 < ℓ) :
    let D := 2*(I.graph.card:ℝ)/n
    let q := max (5*D) ℓ
    Centers.bad (fun v => (deg I.graph v : ℝ)) (min 1 (c*log n/ℓ)) q ≤
      exp (-(c*q/(2*ℓ))*log n) := by
  intro D q
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  apply Centers.page19 (by exact_mod_cast hn) _ (fun i => Nat.cast_nonneg _) _ D c ℓ _ hc hp
  · intro v
    apply Nat.cast_le.mpr
    unfold deg
    exact (card_le_univ _).trans (by simp [Vertex])
  · rw [handshake]
    unfold D
    field_simp

/-- A degree lower bound on every row yields a lower bound on
the number of input edges, independently of the random seed. -/
theorem input_size (I : Input n) (low : ∀ v, D ≤ C*(deg I.graph v : ℝ)) :
    (n:ℝ)*D ≤ 2*C*I.graph.card := by
  have h := sum_le_sum (s:=univ) (fun v _ => low v)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,handshake] at h
  linarith

noncomputable def choiceR (W n : ℕ) : ℝ := √(n:ℝ)/W

theorem rangeR {W : ℕ} (w : 1 ≤ W) (fit : W^2 ≤ n)
    (cp : 1 ≤ C) (large : √(n:ℝ) ≤ D) :
    1 ≤ choiceR W n ∧ choiceR W n ≤ C*D := by
  have t : 1 ≤ (W:ℝ) := by exact_mod_cast w
  have z : (W:ℝ) ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast fit)
  refine ⟨(one_le_div (zero_lt_one.trans_le t)).mpr z,?_⟩
  exact (div_le_self (sqrt_nonneg _) t).trans
    (large.trans (le_mul_of_one_le_left ((sqrt_nonneg _).trans large) cp))

theorem rescale {W : ℕ} (w : 1 ≤ W) (hn : 0 < n) :
    W * ((n:ℝ)*choiceR W n) = n*√(n:ℝ) ∧
    (n:ℝ)^2 / choiceR W n = W * (n*√(n:ℝ)) := by
  have u : (0:ℝ) < W := by exact_mod_cast w
  have v : (0:ℝ) < n := by exact_mod_cast hn
  have r := sqrt_pos.mpr v
  unfold choiceR
  constructor
  · field_simp
  · field_simp
    nlinarith [sq_sqrt v.le]

theorem relative (I : Input n) (low : ∀ v, D ≤ C*(deg I.graph v : ℝ))
    (cp : 1 ≤ C) {A t : ℝ} (a : 0 < A) (large : 2*C*A*√(n:ℝ) ≤ D)
    (cost : t ≤ n*√(n:ℝ)) : A*t ≤ I.graph.card := by
  have pos : 0 < 2*C := by linarith
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 2*C*(A*(n*√(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost a.le) pos.le
    _ = n*(2*C*A*√(n:ℝ)) := by ring
    _ ≤ n*D := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg _)
    _ ≤ _ := input_size I low

end Spanning.Review87
