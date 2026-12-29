import Greedy
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace Better.LongPath
open SimpleGraph Finset
variable {l : ℕ}

def ends (l : ℕ) : Fin (l+1) × Fin (l+1) := (0, Fin.last l)

theorem forced {H : SimpleGraph (Fin (l+1))} (sub : H ≤ pathGraph (l+1))
    (reach : H.Reachable 0 (Fin.last l)) : H = pathGraph (l+1) := by
  obtain ⟨w⟩ := reach
  have step (x y : Fin (l+1)) (xy : x.val + 1 = y.val) : H.Adj x y := by
    by_contra miss
    have before (i : ℕ) (hi : i ≤ w.length) : (w.getVert i).val ≤ x.val := by
      induction i with
      | zero => simp
      | succ i ih =>
        have a := ih (by omega)
        have e := w.adj_getVert_succ hi
        have b := pathGraph_adj.mp (sub e)
        by_contra! bad
        have ex : w.getVert i = x := Fin.ext (by omega)
        have ey : w.getVert (i+1) = y := Fin.ext (by omega)
        exact miss (by rwa [ex,ey] at e)
    have m := before w.length le_rfl
    rw [w.getVert_length,Fin.val_last] at m
    omega
  refine le_antisymm sub ?_
  intro x y adj
  exact (pathGraph_adj.mp adj).elim (step x y) (fun e => (step y x e).symm)

theorem length_edges (l : ℕ) : (pathGraph (l+1)).edgeSet.ncard = l := by
  let f (i : Fin l) := s(i.castSucc,i.succ)
  have inj : Function.Injective f := by
    intro i j eq
    simp only [f,Sym2.eq_iff,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at eq
    exact Fin.ext (by omega)
  have eq : (pathGraph (l+1)).edgeSet = ↑(univ.image f) := by
    have line (x y : Fin (l+1)) (e : x.val+1=y.val) : s(x,y) ∈ univ.image f := by
      let i : Fin l := ⟨x.val,by omega⟩
      have a : i.castSucc = x := Fin.ext rfl
      have b : i.succ = y := Fin.ext e
      exact mem_image.mpr ⟨i,mem_univ _,by simp only [f,a,b]⟩
    ext z
    induction z using Sym2.inductionOn with
    | _ x y =>
      constructor
      · intro a
        rcases pathGraph_adj.mp ((pathGraph (l+1)).mem_edgeSet.mp a) with b|b
        · exact line x y b
        rw [Sym2.eq_swap]
        exact line y x b
      intro h
      obtain ⟨i,_,e⟩ := mem_image.mp h
      rw [← e]
      exact (pathGraph (l+1)).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inl rfl))
  rw [eq,Set.ncard_coe_finset,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- Lines 521–524. One demand, no events, and every edge indispensable. -/
theorem sharp (l : ℕ) :
    let G := pathGraph (l+1)
    let P : Arcs (Fin (l+1)) := {ends l}
    P.card = 1 ∧ G.edgeSet.ncard = l ∧ Nonempty (Scheme G) ∧
    (∀ π : Scheme G, Branch.events π P = ∅ ∧ (overlay π P).ncard = l) ∧
    ∀ H ≤ G, (∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) →
      H = G ∧ H.edgeSet.ncard = l := by
  classical
  intro G P
  have con : ∀ x y, G.Reachable x y := pathGraph_preconnected _
  obtain ⟨ρ,_⟩ := Ties.consistent_scheme G con le_rfl
  have all (H : SimpleGraph (Fin (l+1))) (sub : H ≤ G)
      (dist : ∀ q ∈ P, H.edist q.1 q.2 = G.edist q.1 q.2) : H = G ∧ H.edgeSet.ncard = l := by
    have r : H.Reachable 0 (Fin.last l) := by
      apply SimpleGraph.reachable_of_edist_ne_top
      change H.edist (ends l).1 (ends l).2 ≠ ⊤
      rw [dist _ (mem_singleton_self _)]
      obtain ⟨w,hw⟩ := (con (ends l).1 (ends l).2).exists_walk_length_eq_edist
      rw [← hw]
      exact ENat.natCast_ne_top _
    have e := forced sub r
    exact ⟨e,e.symm ▸ length_edges l⟩
  refine ⟨card_singleton _,length_edges l,⟨ρ⟩,?_,all⟩
  intro π
  obtain ⟨H,e,sub,dist⟩ := overlay_preserves π P
  refine ⟨?_,e ▸ (all H sub dist).2⟩
  apply eq_empty_of_forall_notMem
  intro z hz
  unfold Branch.events at hz
  obtain ⟨_,_,p,hp,q,hq,ne,_⟩ := (mem_filter.mp hz).2
  exact ne ((mem_singleton.mp hp).trans (mem_singleton.mp hq).symm)
end Better.LongPath
