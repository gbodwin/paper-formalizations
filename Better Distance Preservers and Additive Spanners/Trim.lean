import LinePartition
namespace Better.Layers
open Finset
variable {l : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem count_overlay (hl : 0 < l) (d : W) (L : Lines l W) (D : Finset (W × W)) :
    (overlay (choose hl d L) (D.image (anchors l))).ncard = D.card*l := by
  rw [selected_edges,← coe_image,
    Set.ncard_coe_finset,card_image_of_injOn (no_double_count hl L D),card_product,card_range]

theorem layer_edges (hl : 0 < l) (d : W) (L : Lines l W) :
    (graph l W).edgeSet.ncard = Fintype.card W ^ 2 * l := by
  rw [← full_overlay hl d L,count_overlay,card_univ,Fintype.card_prod,sq]

/-- Deleting all the edges of omitted demands leaves exactly the retained
overlay and still serves every retained demand at distance l. No extension
of the scheme to a disconnected trimmed graph is required. -/
theorem trim_lines (hl : 0 < l) (d : W) (L : Lines l W) (D : Finset (W × W)) :
    let π := choose hl d L
    let P := D.image (anchors l)
    ∃ H ≤ graph l W, P.card = D.card ∧ H.edgeSet = overlay π P ∧
      H.edgeSet = (graph l W).edgeSet \ overlay π (Dᶜ.image (anchors l)) ∧
      H.edgeSet.ncard = D.card*l ∧ ∀ p ∈ P, H.edist p.1 p.2 = l := by
  obtain ⟨H,eq,le,serves⟩ := overlay_preserves (choose hl d L) (D.image (anchors l))
  refine ⟨H,le,card_image_of_injective _ ?_,eq,?_,by rw [eq,count_overlay],?_⟩
  · intro x y h
    exact Prod.ext (congrArg (fun p => p.1.2) h) (congrArg (fun p => p.2.2) h)
  · rw [eq,← full_overlay hl d L,selected_edges,selected_edges,selected_edges]
    ext e
    constructor
    · rintro ⟨⟨x,i⟩,h,rfl⟩
      obtain ⟨hx,hi⟩ := mem_product.mp h
      have hu : (x,i) ∈ univ ×ˢ range l := mem_product.mpr ⟨mem_univ _,hi⟩
      refine ⟨⟨_,hu,rfl⟩,?_⟩
      rintro ⟨⟨y,j⟩,hy,ep⟩
      obtain ⟨a,b⟩ := mem_product.mp hy
      have eq' := no_double_count hl L univ (mem_product.mpr ⟨mem_univ y,b⟩) hu ep
      exact mem_compl.mp a ((congrArg Prod.fst eq').symm ▸ hx)
    rintro ⟨⟨⟨x,i⟩,h,rfl⟩,neg⟩
    refine ⟨(x,i),mem_product.mpr ⟨?_,(mem_product.mp h).2⟩,rfl⟩
    by_contra bad
    exact neg ⟨(x,i),mem_product.mpr ⟨mem_compl.mpr bad,(mem_product.mp h).2⟩,rfl⟩
  intro p hp
  rw [serves p hp]
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  let r := choose hl d L (anchors l x)
  have len : r.n = l := (along_walk hl d L x).1
  have bound := walk_bound (H := graph l W) (fun _ _ a => mem_arcs.mp a) r.w
  obtain ⟨n,h,hn⟩ := ENat.le_natCast_iff.mp bound
  obtain ⟨v⟩ := Balls.walk_of_edist h
  exact h.trans (congrArg Nat.cast ((le_antisymm hn (r.sh v)).trans len))
end Better.Layers
