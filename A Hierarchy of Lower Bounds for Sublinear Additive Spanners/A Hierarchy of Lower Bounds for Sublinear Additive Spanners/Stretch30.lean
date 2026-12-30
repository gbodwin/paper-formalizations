import Local30
import Hierarchy.PowerRatio
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.Upper.Promote
open scoped Classical
noncomputable section
namespace Preliminary
variable {V : Type} {G S : Graph V} {E D : Edges V}
  {A B : Set V} {x y : V} {K R L ℓ C I n : ℕ}

theorem Truncated.ratio (T : Truncated G S K R) (hk : 2≤K)
    (hl : 5≤ℓ) (hr : ℓ≤R) (w : Walk G.adj x y n) (h : ℓ^K≤n) :
    ∃ e, Near S x y (n+e) ∧ ℓ*e≤40*K*n := by
  have coarse : Affine G S (ℓ^K) (comp ℓ 1 K) (comp ℓ 1 K * ℓ^K) := by
    apply concat (show 0 < ℓ^K by positivity)
    · exact fun _ _ p => ⟨_,T.exactRange hl hr p le_rfl,(mul_comm _ _).le⟩
    intro a b d p f
    exact ⟨_,T.exactRange hl hr p f, by rw [mul_comm]; exact Nat.le_add_left _ _⟩
  obtain ⟨e,p,b⟩ := coarse _ _ _ w
  have g : ℓ^K*e≤2*comp ℓ 1 K*n := by linarith [Nat.mul_le_mul_left (comp ℓ 1 K) h]
  have v := (comp_bound (by decide : 0<1) (show 4≤ℓ by omega) K).2
  have u : (4*K+2)*(ℓ+2)≤20*K*(ℓ-3) :=
    (Nat.mul_le_mul (show 4*K+2≤5*K by omega) (show ℓ+2≤4*(ℓ-3) by omega)).trans
      (by apply le_of_eq;ring)
  refine ⟨e,p,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<ℓ-3 by omega) (show 0<ℓ^K by positivity))
  linarith only [Nat.mul_le_mul_left (ℓ*(ℓ-3)) g,Nat.mul_le_mul_right n v,
    Nat.mul_le_mul_right (ℓ^K*n) u]

theorem Truncated.stretch (T : Truncated G S K R) (hk : 2≤K)
    (w : Walk G.adj x y n) (hd : 5^K≤n) (hr : n≤R^K) :
    ∃ e, Near S x y (n+e) ∧ (e:ℝ)≤50*K*(n:ℝ)^power K := by
  have y : 4^K≤n := (Nat.pow_le_pow_left (by decide) _).trans hd
  obtain ⟨_,a,b⟩ := scale_bounds (by omega) y
  have hl : 5≤scale n K := by
    by_contra! h
    exact b.not_ge ((Nat.pow_le_pow_left (show scale n K+1≤5 by omega) K).trans hd)
  have r := (Nat.pow_le_pow_iff_left (by omega : K≠0)).mp (a.trans hr)
  obtain ⟨e,p,g⟩ := T.ratio hk hl r w a
  refine ⟨e,p,(power_ratio (by omega) y
    (by exact_mod_cast g : (scale n K:ℝ)*e≤(40*K:ℝ)*n)).trans ?_⟩
  have q : (5:ℝ)≤scale n K := by exact_mod_cast hl
  have z : 1/(scale n K:ℝ)≤1/5 := one_div_le_one_div_of_le (by norm_num) q
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) K)]

end Preliminary
end
