import Amplification
open SimpleGraph Finset Amplification
open scoped Classical
namespace AuthorReview
noncomputable section
variable {V W : Type} {G H : SimpleGraph V} {P : Finset (V × V)}

lemma essential_eq (he : Essential G P) (hs : Spans G H P 0) : H = G := by
  apply le_antisymm hs.1
  intro x y e
  obtain ⟨p,hp,h⟩ := he s(x,y) e
  have le : H.edist p.1 p.2 ≤ G.edist p.1 p.2 := by simpa using hs.2 p hp
  have eq := le_antisymm le (edist_anti hs.1)
  have hr := edist_ne_top_iff_reachable.mp (eq.symm ▸ edist_ne_top_iff_reachable.mpr h.1 :
    H.edist p.1 p.2 ≠ ⊤)
  obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_edist
  have hw' := h.2 (w.mapLe hs.1) (by
    rw [Walk.length_mapLe]
    exact ENat.natCast_inj.mp (hw.trans (eq.trans h.1.coe_dist_eq_edist.symm)))
  rw [mapLe_edges] at hw'
  exact w.edges_subset_edgeSet hw'

theorem essential_main [Fintype V] (he : Essential G P) {k : ℕ} (hk : 0 < k) :
    Output (Fintype.card V) P.card (terminals P).card G.edgeFinset.card k := by
  obtain ⟨M,hm,_,out⟩ := amplification G P hk
  obtain rfl := essential_eq he hm
  exact out

/-- Enough room for the raw edge scale on an auxiliary component. -/
lemma room (n u : ℕ) : n.choose 2*u ≤ (n*u).choose 2 := by
  have two (x : ℕ) : 2*x.choose 2 = x*(x-1) := by
    cases x with
    | zero => simp
    | succ x =>
      have h := Nat.add_one_mul_choose_eq x 1
      simp at h
      rw [Nat.add_sub_cancel, mul_comm 2]; exact h.symm
  by_cases hu : u = 0
  · simp [hu]
  have hl : n ≤ n*u := Nat.le_mul_of_pos_right n (by omega)
  have h := Nat.mul_le_mul_left (n*u) (Nat.sub_le_sub_right hl 1)
  have hh := congrArg (fun x => x*u) (two n)
  nlinarith only [hh,h,two (n*u)]

theorem filler [Fintype V] (G : SimpleGraph V) (u : ℕ) :
    ∃ R : SimpleGraph (Fin (Fintype.card V*u)), R.edgeFinset.card = G.edgeFinset.card*u := by
  let T : SimpleGraph (Fin (Fintype.card V*u)) := ⊤
  have le : G.edgeFinset.card*u ≤ T.edgeFinset.card := by
    unfold T
    rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ G.card_edgeFinset_le_card_choose_two).trans (room _ _)
  obtain ⟨s,hs,h⟩ := exists_subset_card_eq le
  refine ⟨T.deleteEdges ↑(T.edgeFinset \ s),?_⟩
  rw [edgeFinset_deleteEdges,Finset.sdiff_sdiff_eq_self hs,h]

def left (V W : Type) : V ↪ V ⊕ W := ⟨Sum.inl,Sum.inl_injective⟩
def right (V W : Type) : W ↪ V ⊕ W := ⟨Sum.inr,Sum.inr_injective⟩
def augment (G : SimpleGraph V) (R : SimpleGraph W) :=
  G.map (left V W) ⊔ R.map (right V W)

lemma separate (G : SimpleGraph V) (R : SimpleGraph W)
    {x : V} {b : V ⊕ W} (e : (augment G R).Adj (Sum.inl x) b) :
    ∃ y, b = .inl y ∧ G.Adj x y := by
  rcases (sup_adj ..).mp e with l|r
  · obtain ⟨a,c,h,ha,hc⟩ := (map_adj ..).mp l
    have eq : a = x := Sum.inl.inj ha
    exact ⟨c,hc.symm,eq ▸ h⟩
  · obtain ⟨a,c,h,ha,_⟩ := (map_adj ..).mp r
    simp [right] at ha

lemma augment_card [Fintype V] [Fintype W] (G : SimpleGraph V) (R : SimpleGraph W) :
    (augment G R).edgeFinset.card = G.edgeFinset.card + R.edgeFinset.card := by
  have eq : (augment G R).edgeFinset = (G.map (left V W)).edgeFinset ∪ (R.map (right V W)).edgeFinset := by
    rw [← coe_inj,coe_union,coe_edgeFinset,coe_edgeFinset,coe_edgeFinset,augment,edgeSet_sup]
  rw [eq,card_union_of_disjoint,Threshold.map_count,Threshold.map_count]
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro a b
    obtain ⟨u,_,_,hu,_⟩ := (map_adj ..).mp (show (G.map (left V W)).Adj x y from mem_edgeFinset.mp a)
    obtain ⟨v,_,_,hv,_⟩ := (map_adj ..).mp (show (R.map (right V W)).Adj x y from mem_edgeFinset.mp b)
    have h := hu.trans hv.symm
    simp [left,right] at h
end
end AuthorReview
