import Hierarchy.EmuRatio
import Hierarchy.PowerRatio
set_option autoImplicit false
namespace Hierarchy.Upper.Emulator
open scoped Classical
open Fintype
noncomputable section
variable {V : Type} [Fintype V] {γ K : ℕ}

def Guarantee (G : SimpleGraph V) (D : Edges V) (f : ℕ → ℝ) :=
  (∀ x y n, Travel (input G) D x y n → G.Reachable x y ∧ G.dist x y ≤ n) ∧
    ∀ x y, G.Reachable x y → ∃ n, Travel (input G) D x y n ∧ (n:ℝ) ≤ f (G.dist x y)

omit [Fintype V] in
theorem sound (G : SimpleGraph V) (D : Edges V) (x y : V) (n : ℕ)
    (p : Travel (input G) D x y n) : G.Reachable x y ∧ G.dist x y ≤ n := by
  obtain ⟨w,l⟩ := toMathlib (G := G) p.sound
  exact ⟨⟨w⟩,(SimpleGraph.dist_le w).trans l.le⟩

theorem theorem_5_15_four (G : SimpleGraph V) (hg : 0 < γ) (hn : 0 < card V)
    (h : ↑(2*γ+1 : ℕ) ≤ G.egirth) :
    ∃ D : Edges V, (D.card:ℝ) ≤ (13+6*γ:ℝ)*(card V:ℝ)^((1:ℝ)+1/(2*γ+1:ℝ)) ∧
      Guarantee G D (fun d => d+4*(γ:ℝ)) := by
  obtain ⟨D,c,⟨T⟩⟩ := build (G := input G) h hg hn (by decide : 1 ≤ 1)
  refine ⟨D,c.trans ?_,sound G D,?_⟩
  · have hd : den γ 1 = 2*γ+1 := by unfold den;norm_num;omega
    simp only [highSize,Nat.cast_one,Real.one_rpow,mul_one,hd]
    push_cast
    exact le_of_eq (by ring)
  · intro x y p
    have w := ((shortest_iff (G := input G)).mpr ⟨p,rfl⟩).1
    obtain ⟨n,u,l⟩ := T.additive w
    dsimp only
    exact ⟨_,u,by exact_mod_cast l⟩

def envelope (K γ d : ℕ) : ℝ :=
  d + if d < 4^K then 24*(γ:ℝ)*4^K else
    38*K*γ*(d:ℝ)^(1-1/(K:ℝ))

theorem theorem_5_15_general (G : SimpleGraph V) (hg : 0 < γ) (hn : 0 < card V)
    (h : ↑(2*γ+1 : ℕ) ≤ G.egirth) (hk : 2 ≤ K) :
    ∃ D : Edges V, (D.card:ℝ) ≤
      (2*(K:ℝ)+6*γ+11)*(card V:ℝ)^((1:ℝ)+1/den γ K) ∧
      Guarantee G D (envelope K γ) := by
  obtain ⟨D,c,⟨T⟩⟩ := build (G := input G) h hg hn (by omega : 1 ≤ K)
  refine ⟨D,by simpa [highSize] using c,sound G D,?_⟩
  intro x y p
  let d := G.dist x y
  have w : Walk (input G).adj x y d := ((shortest_iff (G := input G)).mpr ⟨p,rfl⟩).1
  change ∃ n : ℕ, _ ∧ (n:ℝ) ≤ envelope K γ d
  unfold envelope
  by_cases hd : d < 4^K
  · obtain ⟨n,u,l⟩ := T.localBound hg w hd.le
    rw [ite_eq_left hd]
    exact ⟨_,u,by exact_mod_cast l⟩
  rw [ite_eq_right hd]
  obtain ⟨hl,lo,_⟩ := scale_bounds (by omega : 0 < K) (le_of_not_gt hd)
  obtain ⟨e,⟨n,u,l⟩,c'⟩ := T.ratio hg hk hl w lo
  refine ⟨_,u,(Nat.cast_le.mpr l).trans ?_⟩
  rw [Nat.cast_add]
  apply add_le_add_right
  have b := power_ratio (e := e) (a := 30*K*γ) (by omega : 0 < K) (le_of_not_gt hd)
    (by exact_mod_cast c')
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl' : (4:ℝ) ≤ scale d K := by exact_mod_cast hl
  have r := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hl'
  linarith only [mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (K:ℝ)*γ),
    show 0 ≤ (K:ℝ)*γ by positivity]
end
end Hierarchy.Upper.Emulator
