import ShortcutComm.Unique
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Appendix A, Theorem 25, items 1 and 2 and their use in Bob's test.
The two players need only their own shortcut outputs to form these sets. -/

namespace ShortcutComm.Paths
open Initial Classical
noncomputable section
variable {V : Type} [DecidableEq V] {x y a b : V} {p : List V} {P : Family V}
  {F H : Graph V} {k D : ℕ}

theorem sparse (w : Walk F x y k) : ∃ W : Edges V, W.card ≤ k ∧ rel W ≤ F ∧ Walk (rel W) x y k := by
  induction w with
  | nil => exact ⟨∅,le_rfl,fun _ _ e => (Finset.notMem_empty _ e).elim,.nil _⟩
  | @cons u v z k e _ ih =>
    obtain ⟨W,hc,hs,hw⟩ := ih
    refine ⟨insert (u,v) W,le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hc),?_,
      .cons (Finset.mem_insert_self _ _) (hw.mono (rel_mono (Finset.subset_insert _ _)))⟩
    intro i j h
    rcases Finset.mem_insert.mp h with he | hm
    · cases he; exact e
    · exact hs i j hm

open Classical in
def unspanned (P : Family V) (H : Graph V) (p : List V) : Edges V :=
  (links p).filter fun e => ¬∃ u v, H u v ∧ Spans P p e.1 e.2 u v

def pending (P : Family V) (H : Graph V) : Edges V :=
  P.biUnion (unspanned P H)

def Fits (P : Family V) (H : Graph V) (D : ℕ) :=
  ∀ p ∈ P, (unspanned P H p).card ≤ D

theorem pending_sub (P : Family V) (H : Graph V) : pending P H ⊆ edges P := by
  intro e he
  obtain ⟨p,hp,hm⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨p,hp,(Finset.mem_filter.mp hm).1⟩

theorem Fits.card (hf : Fits P H D) : (pending P H).card ≤ P.card * D := by
  refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum hf) ?_)
  simp

theorem System.spanned_present (h : System P) (sub : F ≤ graph P) (hv : Valid F H D)
    (e : graph P a b) (hn : (a,b) ∉ pending P H) : F a b := by
  obtain ⟨p,hp,he⟩ := graph_iff.mp e
  have hm : (a,b) ∈ links p := by
    change rel (links p) a b
    rw [links_eq]; exact he
  by_contra hmiss
  apply hn
  refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hm,?_⟩⟩
  rintro ⟨u,v,e,hs⟩
  exact hmiss (h.forced hp he sub (hv.1 u v e) hs)

theorem System.intact (h : System P) (hp : p ∈ P)
    (sub : F ≤ graph P) (hv : Valid F H D) (ht : pathEdges p ≤ F) :
    (unspanned P H p).card ≤ D := by
  obtain ⟨x,hx,y,hy,hs⟩ := ends (h.nonempty p hp)
  obtain ⟨k,hk,t⟩ := hv.2 x y ((hs y hy).1.mono ht)
  obtain ⟨W,hc,hw,wt⟩ := sparse t
  have hu : rel W ≤ Reach (graph P) :=
    le_trans hw (sup_le (fun _ _ e => .edge (sub _ _ e))
      (fun _ _ e => (hv.1 _ _ e).mono sub))
  suffices hsub : unspanned P H p ⊆ W from le_trans (Finset.card_le_card hsub) (le_trans hc hk)
  rintro ⟨a,b⟩ he
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp he
  have ep : rel (links p) a b := hm
  rw [links_eq] at ep
  obtain ⟨ha,hb⟩ := endpoints ep
  have hs' : Spans P p a b x y := ⟨hx,hy,((hs a ha).1.mono (path_le hp)),
    ((hs b hb).2.mono (path_le hp))⟩
  obtain ⟨u,v,e,sp⟩ := h.cross hp ep hu wt hs'
  rcases hw _ _ e with eg | eh
  · obtain ⟨rfl,rfl⟩ := h.single hp ep (sub _ _ eg) sp
    exact e
  · exact False.elim (hn ⟨u,v,eh,sp⟩)

/-- The outside case of Bob's test is safe even on graphs with missing
edges. Only intact paths have to meet the bound on unspanned edges. -/
theorem System.test (h : System P) (sub : F ≤ graph P) (hv : Valid F H D) :
    graph P ≤ F ↔ Fits P H D ∧ rel (pending P H) ≤ F := by
  constructor
  · intro hf
    exact ⟨fun p hp => h.intact hp sub hv (le_trans (path_le hp) hf),
      le_trans (rel_mono (pending_sub _ _)) hf⟩
  · rintro ⟨_,hg⟩ a b e
    by_cases he : (a,b) ∈ pending P H
    · exact hg a b he
    · exact h.spanned_present sub hv e he

end
end ShortcutComm.Paths
