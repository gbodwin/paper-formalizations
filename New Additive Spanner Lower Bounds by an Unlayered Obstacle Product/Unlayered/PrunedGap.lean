import Unlayered.Original
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config)

theorem inject_edges {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (f : V ↪ W) :
    (edges (G.map f)).card = (edges G).card := by
  unfold edges
  convert card_edgeFinset_map f G using 2
  congr 1
  exact Subsingleton.elim ..

theorem edist_active (h : C.Properties) (a : C.Demand) :
    C.pruned.edist (C.livePair a).1 (C.livePair a).2 ≤
    C.product.edist (C.pair a).1 (C.pair a).2 := by
  obtain ⟨p,hp⟩ := (show C.product.Reachable (C.pair a).1 (C.pair a).2 from
    ⟨C.path a⟩).exists_walk_length_eq_edist
  rw [← hp]
  have hl : (C.livePath a).length = (C.path a).length :=
    (Walk.length_mapLe C.restored (C.livePath a)).symm.trans (C.original_length a)
  apply (C.livePath a).edist_le.trans
  rw [hl,ENat.natCast_le_natCast]
  exact h.geodesic a p

theorem shrink {b d : ℕ} (h : C.Properties)
    (hg : ∀ H ≤ C.product, (edges H).card ≤ b*Fintype.card C.Node →
      ∃ p ∈ C.demands, C.product.Reachable p.1 p.2 ∧ C.product.edist p.1 p.2 + d ≤ H.edist p.1 p.2)
    (H : SimpleGraph C.Live) (hH : H ≤ C.pruned) (hb : (edges H).card ≤ b*Fintype.card C.Live) :
    ∃ p ∈ C.liveDemands, C.pruned.Reachable p.1 p.2 ∧
      C.pruned.edist p.1 p.2 + d ≤ H.edist p.1 p.2 := by
  let f : C.Live ↪ C.Node := Function.Embedding.subtype (· ∈ C.active)
  have hl : H.map f ≤ C.product := map_le_iff_le_comap.mpr hH
  have he := (inject_edges H f).le.trans (hb.trans (Nat.mul_le_mul_left b C.live_bounds.2))
  obtain ⟨p,hp,_,hd⟩ := hg _ hl he
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  refine ⟨C.livePair a,mem_image_of_mem _ (mem_univ a),⟨C.livePath a⟩,?_⟩
  exact (add_le_add_left (C.edist_active h a) _).trans
    (hd.trans (map_dist (Embedding.map f H).toHom (C.livePair a).1 (C.livePair a).2))
end
end Unlayered.Product.Config

namespace Unlayered.Round.Setup
open Unlayered.Pairwise SimpleGraph
open scoped Classical
variable {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)

theorem gap_pruned {b : ℕ} (hb : 256*b < P.c) (ht : 4*R.d*R.ro ≤ n) :
    let C := R.config hn
    ∀ H ≤ C.pruned, (edges H).card ≤ b*Fintype.card C.Live →
      ∃ p ∈ C.liveDemands, C.pruned.Reachable p.1 p.2 ∧
        C.pruned.edist p.1 p.2 + R.d ≤ H.edist p.1 p.2 :=
  (R.config hn).shrink (R.properties hn) (R.gap hn hb ht)

end Unlayered.Round.Setup
