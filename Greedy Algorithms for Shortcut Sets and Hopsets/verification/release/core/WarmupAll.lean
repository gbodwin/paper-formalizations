import GreedyShortcuts.UndirectedGreedy
import GreedyShortcuts.WarmupWeighted

namespace GreedyShortcuts.Completion
open Finset DirectedPaths WeightedPaths WeightedGreedy
open GraphGreedy (contribution contribution_eq_zero contribution_mono candidates_card_le)
open WarmupUnweighted (repairMultiplicity blockLength)
open scoped NNReal
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 2.2, including cutoffs 1 through 3. -/
theorem warmup (G : V → V → Prop) (w : V → V → ℝ≥0) (β : ℕ) (hβ : 1 ≤ β)
    (H : Finset (V × V)) (hH : H ⊆ candidates G) (hpos : 0 < potential G w β H) :
    ∃ e ∈ candidates G, repairMultiplicity β * potential G w β H ≤
      (Fintype.card V) ^ 2 * (potential G w β H - potential G w β (insert e H)) := by
  by_cases h : 4 ≤ β
  · exact WarmupWeighted.averaged_progress G w β h H hH hpos
  obtain ⟨p,hp,_⟩ := potential_progress G w β hβ H hH hpos
  let f := fun (A : Finset (V × V)) (d : V × V) =>
    contribution β (hopDistance (augment G A) (augmentWeight G w A) d.1 d.2)
  have hsingle (d : V × V) (hd : d ∈ candidates G) :
      repairMultiplicity β * f H d ≤ ∑ e ∈ candidates G, (f H d - f (insert e H) d) := by
    have hz : f (insert d H) d = 0 :=
      (contribution_eq_zero β _).mpr ((hopDistance_insert_edge G w hH hd).trans hβ)
    have hc : repairMultiplicity β = 1 := by
      simp [repairMultiplicity,show β / 4 = 0 by omega]
    exact le_trans (by rw [hz,hc,one_mul,Nat.sub_zero])
      (Finset.single_le_sum (f := fun e => f H d - f (insert e H) d) (fun _ _ => Nat.zero_le _) hd)
  obtain ⟨e, he, hg⟩ := FiniteCharging.exists_large_drop (candidates G) (candidates G) ⟨p,hp⟩
    (f H) (fun e => f (insert e H)) (repairMultiplicity β)
    (fun e he d hd => contribution_mono β (hopDistance_augment_mono G w hH
      (Finset.insert_subset he hH) (Finset.subset_insert e H) ((mem_candidates G d).mp hd).2))
    hsingle
  exact ⟨e, he, hg.trans (Nat.mul_le_mul_right _ (candidates_card_le G))⟩

theorem unordered (G : V → V → Prop) (w : V → V → ℝ≥0)
    (hG : ∀ ⦃s t⦄, G s t → G t s) (β : ℕ) (hβ : 1 ≤ β)
    (H : Finset (Sym2 V)) (hH : H ⊆ Undirected.candidates G)
    (hpos : 0 < Undirected.potential G w β H) :
    ∃ e ∈ Undirected.candidates G, repairMultiplicity β * Undirected.potential G w β H ≤
      (Fintype.card V)^2 * (Undirected.potential G w β H -
        Undirected.potential G w β (insert e H)) := by
  have ha := Undirected.arcs_subset_candidates G hG hH
  obtain ⟨d,hd,h⟩ := warmup G w β hβ _ ha hpos
  have he : s(d.1,d.2) ∈ Undirected.candidates G := mem_image.mpr ⟨d,hd,rfl⟩
  have hm := potential_mono G w β (Finset.insert_subset hd ha)
    (Undirected.arcs_subset_candidates G hG (Finset.insert_subset he hH))
    (Undirected.insert_arc_subset H d)
  exact ⟨_,he,h.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hm _))⟩

theorem unordered_output (G : V → V → Prop) (w : V → V → ℝ≥0)
    (hG : ∀ ⦃s t⦄, G s t → G t s) (β : ℕ) (hβ : 1 ≤ β) :
    (Undirected.output G w hG β hβ).card ≤
      (Nat.log 2 ((Fintype.card V) ^ 3) + 1) * (16 * (Fintype.card V) ^ 2 / β ^ 2 + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (WarmupBound.blockLength_le _ _ hβ))
  apply (Undirected.system G w hG β hβ).final_card_of_relative_progress
    (blockLength (Fintype.card V) β) (Nat.log 2 ((Fintype.card V)^3)+1)
    (Nat.zero_lt_succ _)
  · intro H hpos
    obtain ⟨e,he,h⟩ := unordered G w hG β hβ H.1 H.2 hpos
    refine ⟨e,he,FiniteCharging.relative_progress _ _ _ _ ?_ h⟩
    unfold repairMultiplicity
    positivity
  · exact (Undirected.potential_le_cube G w β ∅).trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
end GreedyShortcuts.Completion
