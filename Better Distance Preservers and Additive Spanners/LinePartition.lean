import SchemeIff

namespace Better.Layers
open Finset
variable {l : ℕ} {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
theorem assigned_edge (hl : 0 < l) (L : Lines l W) (a b : Point l W)
    (ab : a.1.val+1 = b.1.val) :
    ∃ x : W × W, ∃ i < l, s(a,b) = piece L (x,i) := by
  let x := (L.line a b ⟨0,by omega⟩,L.line a b ⟨l,by omega⟩)
  have ne : a.1 ≠ b.1 := by omega
  have eq := L.unique a b (anchors l x).1 (anchors l x).2 ne (anchor_ne hl x) rfl rfl
  have p : layer l a.1.val = a.1 := Fin.ext (min_eq_left (by omega))
  have q : layer l (a.1.val+1) = b.1 :=
    Fin.ext ((min_eq_left (by omega)).trans ab)
  refine ⟨x,a.1.val,by omega,?_⟩
  simp only [piece,along,p,q,eq,L.left a b ne,L.right a b ne,Prod.mk.eta]

theorem selected_edges (hl : 0 < l) (d : W) (L : Lines l W) (D : Finset (W × W)) :
    overlay (choose hl d L) (D.image (anchors l)) =
      (piece L) '' (↑(D ×ˢ range l) : Set _) := by
  classical
  ext e
  constructor
  · rintro ⟨p,hp,i,hi,rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨len,walk⟩ := along_walk hl d L x
    rw [len] at hi
    exact ⟨(x,i),mem_product.mpr ⟨hx,mem_range.mpr hi⟩,by rw [walk,walk];rfl⟩
  rintro ⟨⟨x,i⟩,h,rfl⟩
  obtain ⟨hx,hi⟩ := mem_product.mp h
  obtain ⟨len,walk⟩ := along_walk hl d L x
  exact ⟨anchors l x,mem_image_of_mem _ hx,i,by rw [len];exact mem_range.mp hi,
    by rw [walk,walk];rfl⟩

theorem full_overlay (hl : 0 < l) (d : W) (L : Lines l W) :
    overlay (choose hl d L) (univ.image (anchors l)) = (graph l W).edgeSet := by
  classical
  obtain ⟨H,eq,le,_⟩ := overlay_preserves (choose hl d L) (univ.image (anchors l))
  apply Set.Subset.antisymm (eq ▸ SimpleGraph.edgeSet_mono le)
  rw [selected_edges]
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro h
    rcases (graph l W).mem_edgeSet.mp h with h|h
    · obtain ⟨x,i,hi,eq⟩ := assigned_edge hl L a b h
      exact ⟨(x,i),mem_product.mpr ⟨mem_univ _,mem_range.mpr hi⟩,eq.symm⟩
    · obtain ⟨x,i,hi,eq⟩ := assigned_edge hl L b a h
      exact ⟨(x,i),mem_product.mpr ⟨mem_univ _,mem_range.mpr hi⟩,eq.symm.trans (Sym2.eq_swap)⟩
end Better.Layers
