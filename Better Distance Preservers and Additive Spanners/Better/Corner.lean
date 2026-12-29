import Better.Hub

namespace Better.Layers
open Finset
variable {l : ℕ} {W : Type} [Fintype W]

theorem forward_distance (L : Lines l W) (x y : Point l W) (h : x.1.val < y.1.val) :
    (graph l W).edist x y = ↑(y.1.val-x.1.val) := by
  have le := walk_bound (H := graph l W) (fun _ _ e => mem_arcs.mp e) (ascend L x y h)
  obtain ⟨n,d,_⟩ := ENat.le_natCast_iff.mp le
  obtain ⟨w⟩ := Balls.walk_of_edist d
  have a := advance w
  exact le_antisymm le (by rw [d]; exact ENat.natCast_le_natCast.mpr (by omega))

def bridge (hl : 1 < l) (d : W) : Point l W := (⟨1,by omega⟩,d)

theorem via_bridge (hl : 1 < l) (d : W) (L : Lines l W) (x : W × W) :
    Balls.Via (graph l W) (bridge hl d) (anchors l x).1 (anchors l x).2 := by
  unfold Balls.Via
  rw [forward_distance L _ _ (show (anchors l x).1.1.val < (bridge hl d).1.val from Nat.zero_lt_one),
    forward_distance L _ _ (show (bridge hl d).1.val < (anchors l x).2.1.val from hl),
    forward_distance L _ _ (show (anchors l x).1.1.val < (anchors l x).2.1.val from by
      simp only [anchors]; omega),← Nat.cast_add]
  congr 1
  simp only [anchors,bridge]
  omega

/-- All ordered pairs from the chosen sources in the first layer to the
chosen sinks in the last layer. -/
noncomputable def across (l : ℕ) (A : Finset W) : Finset (Point l W × Point l W) := by
  classical
  exact (A ×ˢ A).image (anchors l)

omit [Fintype W] in
theorem across_card (l : ℕ) (A : Finset W) : (across l A).card = A.card^2 := by
  classical
  have inj : Function.Injective (anchors (W := W) l) := by
    intro x y e
    exact Prod.ext (congrArg (fun q => q.1.2) e) (congrArg (fun q => q.2.2) e)
  rw [across,card_image_of_injective _ inj,card_product,sq]

theorem across_lower (hl : 0 < l) (d : W) (L : Lines l W) (A : Finset W) :
    A.card^2*l ≤ (overlay (choose hl d L) (across l A)).ncard := by
  classical
  let D := A ×ˢ A
  have sub : (↑((D ×ˢ range l).image (piece L)) : Set _) ⊆
      overlay (choose hl d L) (across l A) := by
    intro e he
    obtain ⟨⟨x,i⟩,h,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hi⟩ := mem_product.mp h
    obtain ⟨len,walk⟩ := along_walk hl d L x
    refine ⟨anchors l x,mem_image_of_mem _ hx,i,?_,?_⟩
    · rw [len]; exact mem_range.mp hi
    rw [walk,walk]
    rfl
  have b := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset,card_image_of_injOn (no_double_count hl L D),
    card_product,card_range,show D.card = A.card^2 by rw [sq]; exact card_product _ _] at b
  exact b

theorem across_tree (hl : 1 < l) (d : W) (L : Lines l W) (A : Finset W) :
    ∃ T ≤ graph l W, T.edgeSet.ncard ≤ Fintype.card (Point l W) ∧
      ∀ q ∈ across l A, T.edist q.1 q.2 = (graph l W).edist q.1 q.2 := by
  classical
  obtain ⟨T,sub,cost,exactHub⟩ := Balls.hub_trees (graph l W) {bridge hl d}
  refine ⟨T,sub,by simpa using cost,?_⟩
  intro q hq
  obtain ⟨x,_,rfl⟩ := mem_image.mp hq
  exact exactHub _ (mem_singleton_self _) _ _ (via_bridge hl d L x)
end Better.Layers
