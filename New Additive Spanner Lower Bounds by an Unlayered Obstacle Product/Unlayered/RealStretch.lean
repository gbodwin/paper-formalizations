import Unlayered.RealErrors
import Unlayered.Multiplicative
namespace Unlayered.RealBounds
open SimpleGraph
noncomputable section
variable {n : ℕ} {G H : Graph n} {b k : ℝ}

def Stretch (G H : Graph n) (k : ℝ) :=
  H ≤ G ∧ ∀ s t, G.Reachable s t → H.Reachable s t ∧
    (H.dist s t : ℝ) ≤ k*G.dist s t

theorem ceil_stretch (h : Stretch G H k) : Multiplicative G H ⌈k⌉₊ := by
  refine ⟨h.1,?_⟩
  intro s t hr
  obtain ⟨ht,hk⟩ := h.2 s t hr
  rw [← ht.coe_dist_eq_edist,← hr.coe_dist_eq_edist,← ENat.natCast_mul,
    ENat.natCast_le_natCast]
  exact_mod_cast hk.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil k) (Nat.cast_nonneg _))

theorem exact_stretch {m : ℕ} (h : Multiplicative G H m) : Stretch G H m := by
  refine ⟨h.1,?_⟩
  intro s t hr
  have hs := h.2 s t hr
  rw [← hr.coe_dist_eq_edist,← ENat.natCast_mul] at hs
  have ht : H.Reachable s t := edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hs)
  rw [← ht.coe_dist_eq_edist,ENat.natCast_le_natCast] at hs
  exact ⟨ht,by exact_mod_cast hs⟩

theorem upper (G : Graph n) : ∃ H : Graph n, Budget H 2 ∧ Stretch G H (2*(n.log2+1)) := by
  obtain ⟨H,he,hh⟩ := Unlayered.theorem1.1 n G
  refine ⟨H,?_,?_⟩
  · unfold Budget;exact_mod_cast he
  · exact_mod_cast exact_stretch hh

theorem lower (k : ℕ → ℝ) (hk : SubLog (fun n => ⌈k n⌉₊)) (b : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : Graph n, ∀ H, Budget H b → ¬ Stretch G H (k n) := by
  obtain ⟨N,hN⟩ := Unlayered.theorem1.2 _ hk ⌈b⌉₊
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨G,hG⟩ := hN _ hn
  exact ⟨G,fun H hs ht => hG H (round_budget hs) (ceil_stretch ht)⟩
end
end Unlayered.RealBounds
