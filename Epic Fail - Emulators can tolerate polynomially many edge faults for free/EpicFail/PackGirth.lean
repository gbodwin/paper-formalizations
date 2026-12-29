import EpicFail.Pack
noncomputable section
namespace EpicFail.Pack
open EpicFail.Odd EpicFail.Search
variable {K : Type} [Fintype K] [Field K] [DecidableEq K] {S : Finset K}
  {u v : V S} {l : List (V S)}

theorem project_walk (p : Within (graph S) u l) :
    Within (Wenger.graph K 0) (proj u) (l.map proj) ∧
    ∀ z ∈ u::l, z.1 = u.1 := by
  induction l generalizing u with
  | nil => simp [Within,edges]
  | cons v l ih =>
    have a := induced.mp (p s(u,v) (by simp [edges]))
    obtain ⟨h,t⟩ := ih (u := v) (fun e he => p e (List.mem_cons_of_mem _ he))
    refine ⟨?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact a.2
      · exact h e he
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · rfl
      · exact (t z hz).trans a.1.symm

theorem project (p : Path (graph S) v u l) :
    Path (Wenger.graph K 0) (proj v) (proj u) (l.map proj) := by
  obtain ⟨h,t⟩ := project_walk p.inc
  refine ⟨h,by rw [List.getLastD_map,p.finish],?_⟩
  exact p.simple.map_on (fun x hx y hy => faithful ((t x hx).trans (t y hy).symm))

theorem girth (S : Finset K) : Baseline.HighGirth (graph S) 3 := by
  let _ : DecidableEq (V S) := inferInstance
  intro C sub cy
  have min := cy.min_size
  obtain ⟨G,x,q,hq,rfl⟩ := cy
  rw [List.toFinset_card_of_nodup hq.isCircuit.isTrail.edges_nodup] at min ⊢
  cases q with
  | nil => simp at min
  | @cons x y _ h w =>
    have uv := sub (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hw := (SimpleGraph.Walk.cons_isCycle_iff w h).mp hq
    obtain ⟨l,path,_,he⟩ := fromWalk w hw.1
      (fun e he => sub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ he)))
    rw [SimpleGraph.Walk.edges_cons,List.length_cons,he,edges_length] at min ⊢
    have a := Wenger.long (induced.mp uv).2 _ (project path) (by rw [List.length_map]; omega)
    rw [List.length_map] at a
    omega

theorem no_blocks (S : Finset K) (r : Sym2 (V S) → ℕ) : Double (graph S) r 3 ∅ := by
  refine ⟨by simp,?_⟩
  intro C sub cy e _
  have h := girth S C sub cy
  constructor <;> intro <;> omega

end EpicFail.Pack
