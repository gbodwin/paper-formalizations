import Span24
noncomputable section
open scoped Classical
open Finset Greedy
namespace Walsh
variable {I : Type} [Fintype I] (C : Cube I)

open Wrap
variable {J' : Type} [Fintype J'] {k : ℕ} [Nonempty I]
variable (B : J' → Box (Pt I) (Pt I)) (hb : value B = Function.uncurry Y)
include C hb

theorem exponential : 2^Fintype.card I ≤ (signatures B).card := by
  have h := separate C
  have e (x y : I → Bool) :
      (if value B (pt C x,anti C y) = 1 then (1:ℝ) else 0) = @ite ℝ (x=y) (Classical.propDecidable _) 1 0 := by
    rw [hb]
    by_cases a : x=y
    · subst y;simp [anti_one]
    have n : Function.uncurry Y (pt C x,anti C y) ≠ 1 :=
      fun g => a (h.2 x y (g.trans (anti_one C x).symm))
    rw [ite_eq_right n,ite_eq_right a]
  simpa only [Fintype.card_fun,Fintype.card_bool] using
    identity_cost B (pt C) (anti C) (fun z => if z=1 then 1 else 0) (by norm_num) e

theorem chromatic {c : Finset J' → Fin k} (hc : Proper (signatures B) c) :
    2^Fintype.card I ≤ 2*k*Fintype.card J' :=
  (exponential C B hb).trans (color_size hc fun S h => ((realized B S).mp h).2)

theorem large_crowds :
    2^Fintype.card I ≤ Fintype.card J' + (Fintype.card J').choose 2 + (crowds B).card := by
  let F := powersetCard 1 (univ : Finset J')
  let G := powersetCard 2 (univ : Finset J')
  have sub : signatures B ⊆ F ∪ G ∪ crowds B := by
    intro S hs
    obtain ⟨⟨p,hp⟩,h⟩ := (realized B _).mp hs
    rcases (show S.card=1 ∨ S.card=2 ∨ 2 < S.card by omega) with a|a|a
    · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr ⟨subset_univ _,a⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr ⟨subset_univ _,a⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_univ _,hp⟩,a⟩)
  apply (exponential C B hb).trans
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_right (by simpa [F,G] using card_union_le F G) _

theorem crowded_colors {c : Finset J' → Fin k} (hc : Proper (crowds B) c) :
    2^Fintype.card I ≤ Fintype.card J' + (Fintype.card J').choose 2 + 2*k*Fintype.card J' := by
  apply (large_crowds C B hb).trans
  apply Nat.add_le_add_left
  apply color_size hc
  intro S hs
  exact lt_trans (by decide : 0 < 2) (mem_filter.mp hs).2

theorem crowded_edges (hk : 0 < k)
    (h : Fintype.card J' + (Fintype.card J').choose 2 + 2*k*Fintype.card J' < 2^Fintype.card I) :
    k*(k+1) ≤ Wrap.edges (crowds B) := by
  by_contra! n
  obtain ⟨_,hc⟩ := colorable _ hk n
  exact h.not_ge (crowded_colors C B hb hc)
end Walsh
