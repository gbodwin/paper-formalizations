import BodwinFlics.Exponents
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! §1.1. The strict inequality in the first strengthened conjecture is
essential. No claim is made about an exact even integer girth. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners

def Above {n : ℕ} (X : Input n) (g : ℝ) := WeightedGirthAbove X.G X.w g

/-- Unit edge weights, extended to all pairs for convenience. -/
def UnitWeight {n : ℕ} (Y : Input n) : Prop := ∀ e, Y.w e = 1

def StrictMax (n : ℕ) (g : ℝ) : Prop :=
  ∃ Y : Input n, UnitWeight Y ∧ Above Y g ∧
    ∀ X : Input n, Above X g → X.ratio X.G ≤ Y.ratio Y.G

attribute [local instance] Classical.propDecidable

theorem unweighted_ratio {n : ℕ} (X : Input n) (hu : UnitWeight X) :
    X.ratio X.G = (X.G.edgeFinset.card:ℝ) / (n-1:ℝ) := by
  have ht : (X.T.edgeFinset.card : ℝ) + 1 = n := by
    have h := X.mst.2.1.card_edgeFinset
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  unfold Input.ratio lightness
  rw [totalWeight_eq_card_mul X.G X.w 1 (fun e _ => hu e),
      totalWeight_eq_card_mul X.T X.w 1 (fun e _ => hu e), mul_one, mul_one,
      show (X.T.edgeFinset.card : ℝ) = (n:ℝ)-1 by linarith]

theorem unweighted_moore {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (X : Input n)
    (hu : UnitWeight X) (hg : Above X (2*(k:ℝ))) :
    X.ratio X.G ^ k ≤ 4^k * (n:ℝ) := by
  have high : HighGirth X.G (2*k) := by
    intro a p h
    have hlen := length_gt_of_weightedGirth (fun e _ => X.positive e) hg p h
    exact_mod_cast hlen
  have h := moore_edge_bound X.G k hk high
  rw [Fintype.card_fin] at h
  have hm : (X.G.edgeFinset.card:ℝ)^k ≤ 2^k * (n:ℝ)^(k+1) := by exact_mod_cast h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ)-1 := by linarith
  rw [unweighted_ratio X hu, div_pow]
  apply (div_le_iff₀ (pow_pos hpos k)).mpr
  calc
    _ ≤ 2^k * (n:ℝ)^(k+1) := hm
    _ = (2*(n:ℝ))^k * n := by rw [mul_pow, pow_succ, mul_assoc]
    _ ≤ (4*((n:ℝ)-1))^k * n := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) k) (Nat.cast_nonneg n)
    _ = _ := by rw [mul_pow]; ring

theorem scale_small {k n : ℕ} {A D ε : ℝ} (hD : 0 < D)
    (hε : Scale k n A ε) (hn : D^(2*k-1)*A < n) : D*ε < 1 := by
  by_contra! h
  have hpow := one_le_pow₀ h (n := 2*k-1)
  apply hn.not_ge
  calc
    (n:ℝ) ≤ (D*ε)^(2*k-1)*n := le_mul_of_one_le_left (Nat.cast_nonneg n) hpow
    _ = D^(2*k-1) * (ε^(2*k-1)*n) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hε.2.2.2 (by positivity)

/-- The strict variant fails at every sufficiently large size in the
constructed family. The proof compares all unit-weight competitors. -/
theorem strict_gap_of_girth {k : ℕ} (hk : 2 ≤ k) (hf : GirthFamily k) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ X : Input n, Above X (2*(k:ℝ)) ∧
      ∀ Y : Input n, UnitWeight Y → Above Y (2*(k:ℝ)) → Y.ratio Y.G < X.ratio X.G := by
  obtain ⟨A,B,_,hB,n₀,hf⟩ := hf
  let D : ℝ := B * 4^k
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (D^(2*k-1)*A)
  refine ⟨max n₀ (max 2 m),fun n hn => ?_⟩
  obtain ⟨hn₀,h2,hmn⟩ := (show n₀ ≤ n ∧ 2 ≤ n ∧ m ≤ n by omega)
  obtain ⟨ε,X,hε,hg,hl⟩ := hf n hn₀
  have hsmall := scale_small hD hε (hm.trans_le (Nat.cast_le.mpr hmn))
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨X, ?_, ?_⟩
  · intro a p hp e he
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith [hε.1] :
      2*(k:ℝ) ≤ (1+ε)*(2*(k:ℝ))) (X.nonneg e)) (hg a p hp e he)
  · intro Y hu hy
    by_contra! hxy
    have hle := (pow_le_pow_left₀ (X.ratio_nonneg X.G) hxy k).trans
      (unweighted_moore h2 (by omega : 1 ≤ k) Y hu hy)
    have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact (lt_irrefl (n:ℝ)) (calc
      (n:ℝ) ≤ B * ε * X.ratio X.G ^ k := hl
      _ ≤ B * ε * (4^k * (n:ℝ)) := mul_le_mul_of_nonneg_left hle (mul_pos hB hε.1).le
      _ = D * ε * n := by unfold D; ring
      _ < n := mul_lt_of_lt_one_left hnpos hsmall)

theorem corollary8_strict_of_reduction (h : GC 1 → GirthFamily 2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ¬ StrictMax n 4 := by
  obtain ⟨n₀,hgap⟩ := strict_gap_of_girth (k := 2) le_rfl (h gc_one)
  norm_num at hgap
  refine ⟨n₀,fun n hn => ?_⟩
  rintro ⟨Y,hu,hy,hmax⟩
  obtain ⟨X,hx,hlt⟩ := hgap n hn
  exact (hlt Y hu hy).not_ge (hmax X hx)

end BodwinFlics
