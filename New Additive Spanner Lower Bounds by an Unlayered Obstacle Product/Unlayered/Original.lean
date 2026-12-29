import Unlayered.LiveRoutes
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config)

structure OriginalProperties : Prop where
  size : C.ow*C.oh*(C.iw*C.ih) ≤ Fintype.card C.Live ∧
    Fintype.card C.Live ≤ 2*(C.ow*C.oh*(C.iw*C.ih))
  count : C.liveDemands.card = C.ro/2*(C.oh/2)*C.outer.card
  disjoint : ((univ : Finset C.Demand) : Set C.Demand).PairwiseDisjoint
    (fun a => (C.originalPath a).edges.toFinset)
  lengths : ∀ a : C.Demand, C.ow*C.iw ≤ 4*(C.ro*C.ri)*(C.originalPath a).length ∧
    C.ro*C.ri*(C.originalPath a).length ≤ 8*(C.ow*C.iw)
  dense : Fintype.card C.Live*C.inner.card ≤ 128*(edges C.original).card
  paths : ∀ a : C.Demand, (C.originalPath a).IsPath

theorem before_pruning (hm : 0 < C.m) (h : C.Properties) : C.OriginalProperties where
  size := ⟨C.live_bounds.1,C.live_bounds.2.trans h.vertices.2⟩
  count := C.live_pairs
  disjoint := C.original_disjoint hm
  lengths a := by rw [original_length];exact h.lengths a
  dense := by
    rw [C.original_count]
    have he : (edges C.product).card ≤ (edges C.full).card :=
      card_le_card (edgeFinset_mono C.sub_full)
    exact (Nat.mul_le_mul_right _ C.live_bounds.2).trans
      (h.density.1.trans (Nat.mul_le_mul_left _ he))
  paths a := C.original_simple a (h.paths a)

theorem active_density (h : C.Properties) :
    Fintype.card C.Live*C.inner.card ≤ 128*(edges C.pruned).card ∧
    (edges C.pruned).card ≤ 16*Fintype.card C.Live*C.inner.card := by
  rw [pruned_count]
  have hu := h.vertices.2.trans (Nat.mul_le_mul_left 2 C.live_bounds.1)
  exact ⟨(Nat.mul_le_mul_right _ C.live_bounds.2).trans h.density.1,
    h.density.2.trans (Nat.mul_le_mul_right _ (by omega))⟩
end
end Unlayered.Product.Config

namespace Unlayered.Round.Setup
open Unlayered.Pairwise
/-- Lemma 4 on the original graph with unpruned copies and no reserved slots. -/
theorem lemma4 {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n) :
    (R.config hn).OriginalProperties :=
  (R.config hn).before_pruning (R.positive hn) (R.properties hn)
end Unlayered.Round.Setup
