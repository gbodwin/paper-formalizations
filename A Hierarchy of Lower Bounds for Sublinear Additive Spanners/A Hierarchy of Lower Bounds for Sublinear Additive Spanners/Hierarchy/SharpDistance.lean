import Hierarchy.SharpRate
set_option autoImplicit false
namespace Hierarchy.Upper
open Peel
noncomputable section
variable {V : Type} {G S : Graph V} {x y : V} {K R n d e : ℕ}

/-- Guarantees for the actual output at the original truncation parameter. -/
structure Sharp (G S : SimpleGraph V) (K R : ℕ) : Prop where
  original : Satisfies G S K R 1
  block : ∀ x y, G.Reachable x y → ∀ ℓ, 4 ≤ ℓ → ℓ ≤ R → G.dist x y ≤ ℓ^K →
    S.dist x y ≤ G.dist x y + Peel.cost ℓ K
  power : ∀ x y, G.Reachable x y → G.dist x y ≤ R^K →
    (S.dist x y : ℝ) ≤ G.dist x y +
      coefficient K (G.dist x y) * (G.dist x y:ℝ)^(1-1/(K:ℝ))
  affine : ∀ x y, G.Reachable x y →
    R*(R-3)*(S.dist x y-G.dist x y) ≤ 4*K*(R+2)*(G.dist x y + R^K)

theorem Layers.sharp (T : Layers G S K R 1 2) (hk : 2 ≤ K) (hr : 4 ≤ R) :
    Sharp G.simple S.simple K R := by
  have init := T.satisfies (by decide) hk hr
  have block (x y) (q : G.simple.Reachable x y) (ℓ) (hl : 4 ≤ ℓ) (hu : ℓ ≤ R)
      (hd : G.simple.dist x y ≤ ℓ^K) :
      S.simple.dist x y ≤ G.simple.dist x y + Peel.cost ℓ K := by
    have w := ((shortest_iff (G := G)).mpr ⟨q,rfl⟩).1
    obtain ⟨_,p,l⟩ := T.sharpBlock hk hl hu w hd
    obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
    exact (SimpleGraph.dist_le v).trans (hv.trans_le l)
  refine ⟨init,block,?_,?_⟩
  · intro x y q h
    let d := G.simple.dist x y
    let e := S.simple.dist x y - d
    have de : (S.simple.dist x y:ℝ) ≤ d+(e:ℝ) := by
      exact_mod_cast (show S.simple.dist x y ≤ d+e by unfold e; omega)
    apply de.trans
    apply add_le_add_right
    by_cases a : 4^K ≤ d
    · obtain ⟨hl,hu,hb⟩ := ceiling hk a h
      have u := block x y q _ hl hu hb
      apply Peel.convert hk a hl (Nat.le_ceil _) (Nat.ceil_lt_add_one
        (by unfold root; positivity : (0:ℝ) ≤ root K d)).le
      exact Nat.sub_le_iff_le_add'.mpr u
    change (e:ℝ) ≤ coefficient K d * (d:ℝ)^(1-1/(K:ℝ))
    rw [coefficient,ite_eq_right a]
    rcases Nat.eq_zero_or_pos d with z|z
    · have w := ((shortest_iff (G := G)).mpr ⟨q,rfl⟩).1
      obtain ⟨f,u,v,_⟩ := line w
      have eq : x=y := by change f d = y at v; rw [z,u] at v; exact v
      have he : e=0 := by simp [e,eq]
      rw [he,Nat.cast_zero]
      positivity
    have ez : e ≤ Peel.cost 4 K :=
      Nat.sub_le_iff_le_add'.mpr (block x y q 4 (by decide) hr (le_of_not_ge a))
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast z
    have h2 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have he : 0 ≤ 1-1/(K:ℝ) :=
      sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h2).trans (by norm_num))
    exact (Nat.cast_le (α := ℝ) |>.mpr ez).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_rpow h1 he))
  · intro x y q
    have w := ((shortest_iff (G := G)).mpr ⟨q,rfl⟩).1
    obtain ⟨u,⟨_,p,l⟩,hu⟩ := T.sharpAffine hk hr le_rfl _ _ _ w
    obtain ⟨v,hv⟩ := toMathlib (G := S.simple) p
    have h := (SimpleGraph.dist_le v).trans (hv.trans_le l)
    rw [Nat.mul_add]
    exact (Nat.mul_le_mul_left _ (show S.simple.dist x y-G.simple.dist x y ≤ u by omega)).trans hu
end
end Hierarchy.Upper
