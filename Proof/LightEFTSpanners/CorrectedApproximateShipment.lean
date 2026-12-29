import LightEFTSpanners.CorrectedAffineTest

/-! One-sided tolerances suffice for the compact constraints. Sum
over the two rectangles S × S and S × Sᶜ to bound the entire deficit
of a cut, without listing any cuts in the algorithm. -/
namespace LightEFTSpanners.Flow
open SimpleGraph Finset ConnectivityCuts
variable {n : ℕ}

structure WeakShipment (G : SimpleGraph (V n)) [DecidableRel G.Adj] (x : Sym2 (V n) → ℚ)
    (a b : V n) (k : ℕ) (y : V n → V n → ℚ) (δ : ℚ) : Prop where
  skew : ∀ u v, y u v + y v u ≤ δ
  cap : ∀ u v, y u v ≤ capQ G x u v + δ
  balance : ∀ u, (k:ℚ)*((point a u:ℚ)-(point b u:ℚ)) ≤ ∑ v, y u v + δ

def allowance (n : ℕ) := 1+n+n*n+n*n

theorem rectangle (S T : Finset (V n)) {δ : ℚ} (hd : 0 ≤ δ) :
    ∑ _u ∈ S, ∑ _v ∈ T, δ ≤ (n:ℚ)*n*δ := by
  simp only [sum_const,nsmul_eq_mul,← mul_assoc]
  have hb (D : Finset (V n)) : (D.card:ℚ) ≤ n := by
    exact_mod_cast (show D.card ≤ n by simpa using card_le_univ D)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb _) (hb _) (by positivity) (by positivity)) hd

theorem weak_cut {G : SimpleGraph (V n)} [DecidableRel G.Adj] {x : Sym2 (V n) → ℚ}
    {a b : V n} {k : ℕ} {y : V n → V n → ℚ} {δ : ℚ} (hd : 0 ≤ δ)
    (h : WeakShipment G x a b k y δ) (S : Finset (V n)) (ha : a ∈ S) (hb : b ∉ S) :
    (k:ℚ) ≤ (∑ e ∈ edges G ↑S, x e) + allowance n * δ := by
  have hi : (∑ u ∈ S, ∑ v ∈ S, y u v) + (∑ u ∈ S, ∑ v ∈ S, y u v) ≤ (n:ℚ)*n*δ := by
    conv_lhs => arg 2; rw [sum_comm]
    rw [← sum_add_distrib]
    simp only [← sum_add_distrib]
    exact (sum_le_sum fun u _ => sum_le_sum fun v _ => h.skew u v).trans (rectangle _ _ hd)
  have ho : ∑ u ∈ S, ∑ v ∈ Sᶜ, y u v ≤ (∑ e ∈ edges G ↑S, x e) + (n:ℚ)*n*δ := by
    rw [← capacity_sum]
    apply le_trans _ (add_le_add le_rfl (rectangle S Sᶜ hd))
    simp only [← sum_add_distrib]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => h.cap u v
  have hf : (k:ℚ) ≤ ∑ u ∈ S, ((∑ v, y u v) + δ) := by
    have hh := sum_le_sum (s:=S) fun u _ => h.balance u
    simp only [← mul_sum,sum_sub_distrib] at hh
    simpa [point,ha,hb] using hh
  have hc : (S.card:ℚ)*δ ≤ n*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)) hd
  have he : (∑ u ∈ S, ∑ v, y u v) =
      (∑ u ∈ S, ∑ v ∈ S, y u v) + ∑ u ∈ S, ∑ v ∈ Sᶜ, y u v := by
    rw [← sum_add_distrib]; simp only [sum_add_sum_compl]
  rw [sum_add_distrib,he,sum_const,nsmul_eq_mul] at hf
  unfold allowance
  push_cast
  linarith [show 0 ≤ (n:ℚ)*n*δ by positivity]

end LightEFTSpanners.Flow
