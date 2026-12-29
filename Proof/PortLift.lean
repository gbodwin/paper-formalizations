import Ports
namespace LightEFTSpanners.NativeWeighted.Layers.Ports
open Finset Raw LightSpanners
open scoped NNReal
variable {n m N q : ℕ} {p : Ports n m N} {G : Graph (Fin n) (Fin m)} {A B : Ids m}
variable {F : Finset (Key N)}

theorem decode (h : Layout p G A q) {x y : Fin N}
    (ha : (p.up A).Adj x y) :
    p.home x = p.home y ∨ ∃ e ∈ A, s(x,y) = p.key e ∧ G.IsLink e (p.home x) (p.home y) := by
  rcases ha with hi|he
  · exact Or.inl hi.2
  obtain ⟨e,hm,hk⟩ := mem_image.mp (((mem_edgeGraph _ _).mp
    ((edgeGraph _).mem_edgeSet.mpr he)).1)
  refine Or.inr ⟨e,hm,hk.symm,?_⟩
  rw [key,Sym2.eq_iff] at hk
  rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.link e hm
  · exact (h.link e hm).symm

theorem lift_walk (h : Layout p G A q) (hs : B ⊆ A) (hF : F.card ≤ q)
    {u v : G.vertexSet} (r : Walk G B (p.down A F) u v) :
    ∀ x y, p.home x = u.val → p.home y = v.val → (afterFaults (p.up B) F).Reachable x y := by
  induction r with
  | nil =>
    intro x y hx hy
    exact inside h hF B (hx.trans hy.symm)
  | @cons u v z e l he hf r ih =>
    intro x y hx hy
    have hnf : p.key e ∉ F := fun h' => hf (mem_filter.mpr ⟨hs he,h'⟩)
    have step := (show (afterFaults (p.up B) F).Adj (p.a e) (p.b e) from
      SimpleGraph.deleteEdges_adj.mpr ⟨up_edge h hs he,hnf⟩).reachable
    rcases (h.link e (hs he)).eq_and_eq_or_eq_and_eq l with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact (inside h hF B (hx.trans ha.symm)).trans (step.trans (ih _ y hb hy))
    · exact (inside h hF B (hx.trans hb.symm)).trans (step.symm.trans (ih _ y ha hy))

theorem up_preserves (h : Layout p G A q) (hb : IsConnectivityPreserver G A B q) :
    IsFTConnectivityPreserver (p.up A) (p.up B) q := by
  have hsub : p.up B ≤ p.up A := by
    unfold up
    apply sup_le le_sup_left
    intro x y hxy
    right
    rw [← SimpleGraph.mem_edgeSet,mem_edgeGraph] at hxy ⊢
    exact ⟨image_subset_image hb.1 hxy.1,hxy.2⟩
  refine ⟨hsub,?_⟩
  intro F hf x y
  refine ⟨MultigraphCuts.reachable_of_edge_routes _ _ ?_,fun r =>
    r.mono (afterFaults_mono hsub F)⟩
  intro a b hab
  obtain ⟨ha,hn⟩ := SimpleGraph.deleteEdges_adj.mp hab
  rcases decode h ha with heq|⟨e,he,hkey,hl⟩
  · exact inside h hf B heq
  have hsize : (p.down A F).card ≤ q := by
    apply le_trans _ hf
    apply card_le_card_of_injOn p.key
    · exact fun _ he' => (mem_filter.mp he').2
    · exact h.inj.mono (show (p.down A F : Set (Fin m)) ⊆ A from fun _ he' => (mem_filter.mp he').1)
  have hn' : e ∉ p.down A F := fun h' => hn (hkey.symm ▸ (mem_filter.mp h').2)
  obtain ⟨r⟩ := hb.2 _ hsize ⟨_,hl.left_mem⟩ ⟨_,hl.right_mem⟩
    ⟨.cons e hl he hn' (.nil _)⟩
  exact lift_walk h hb.1 hf r a b rfl rfl

attribute [local instance] Classical.propDecidable
theorem projected (h : Layout p G A q) {K : SimpleGraph (Fin N)}
    (hK : K ≤ p.up A) {x y : Fin N} (hr : K.Reachable x y) :
    Nonempty (Walk G (p.down A K.edgeFinset) ∅
      ⟨p.home x,h.all _⟩ ⟨p.home y,h.all _⟩) := by
  classical
  obtain ⟨r⟩ := hr
  induction r with
  | nil => exact ⟨.nil _⟩
  | @cons x y z hxy r ih =>
    rcases decode h (hK hxy) with heq|⟨e,he,hkey,hl⟩
    · rw [show (⟨p.home x,h.all _⟩ : G.vertexSet) = ⟨p.home y,h.all _⟩ from Subtype.ext heq]
      exact ih
    have hm : e ∈ p.down A K.edgeFinset := mem_filter.mpr
      ⟨he, hkey ▸ SimpleGraph.mem_edgeFinset.mpr ((K.mem_edgeSet).mpr hxy)⟩
    exact ⟨.cons e hl hm (by simp) ih.some⟩

end LightEFTSpanners.NativeWeighted.Layers.Ports
