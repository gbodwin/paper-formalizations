import Unlayered.Totals
namespace Unlayered.Round.Setup
open Unlayered.Pairwise Inner Grid SimpleGraph
variable {P : Param}

theorem displacement_eq (a : P.Idx) :
    x (target P.hi a) - x a.1.val = (len P.hi a : ℤ)*X P.r P.c (P.tag a) ∧
    y (target P.hi a) - y a.1.val = (len P.hi a : ℤ)*Y P.c (P.tag a) := by
  obtain ⟨hx,hy⟩ := (spec P.hi a).choose_spec.1
  rw [P.components] at hx hy
  exact ⟨sub_eq_iff_eq_add'.mpr hx,sub_eq_iff_eq_add'.mpr hy⟩

theorem deviation_bound (a b : P.Idx) {s : Place P} (hs : Start P.r s) :
    2*|δ (x s) (x (target P.hi b)) (x a.1.val) (x (target P.hi a))| ≤ P.r := by
  have h := (InnerGrid.equal_x P.hi P.divides b).trans (InnerGrid.equal_x P.hi P.divides a).symm
  change x (target P.hi b) - x b.1.val = x (target P.hi a) - x a.1.val at h
  have hx : 1 ≤ x s := by unfold x;omega
  have hy : 1 ≤ x b.1.val := by unfold x;omega
  have h₁ := hs.1
  have h₂ := b.1.property.1
  unfold δ
  rw [abs_eq_max_neg,mul_max_of_nonneg _ _ (by decide : (0 : ℤ) ≤ 2)]
  apply max_le <;> omega

/-- Lemma 15 for every reachable incident output, including different
stripes and subgraphs of the original copy. -/
theorem lemma15 (a b : P.Idx) {s : Place P} (hs : Start P.r s)
    {H : SimpleGraph (Place P)} (hH : H ≤ insideGrid P)
    (hp : H.Reachable s (target P.hi b)) :
    let d := (H.dist s (target P.hi b) : ℤ) - len P.hi a
    let dx := δ (x s) (x (target P.hi b)) (x a.1.val) (x (target P.hi a))
    let dy := δ (y s) (y (target P.hi b)) (y a.1.val) (y (target P.hi a))
    dy + P.tag a*dx ≤ d * Inner.scale P.r P.c (P.tag a) := by
  have h := deviation_bound a b hs
  have hu : Uses H x y P.r P.c := fun _ _ e => inner_uses (hH e)
  dsimp only [δ,Inner.scale] at h ⊢
  obtain ⟨hx,hy⟩ := displacement_eq a
  rw [hx] at h
  rw [hx,hy]
  have hh := graphDistance radius_inner (P.valid a) hu hp (len P.hi a)
    (by linarith only [h,le_abs_self (x (target P.hi b)-x s-(len P.hi a : ℤ)*X P.r P.c (P.tag a))])
  linarith only [hh]
end Unlayered.Round.Setup
