import Oracle.Exceptions

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section

/-- A proper subset and a balanced pivot. -/
theorem proper_examples :
    let G : SimpleGraph (Fin 3) := ⊤
    let X : Finset (Fin 3) := {0,1}
    G.Connected ∧ Geodetic G ∧ Bound G 2 ∧ ¬Bound G 1 ∧
    X ⊂ univ ∧ Star G 0 X ∧ (0 : Fin 3) ∈ X ∧
    ¬Star G 0 (X \ desc G 0 X 0) ∧
    Split G 2 0 X 1 ∧
    0 ∈ X \ desc G 0 X 1 ∧ 1 ∈ desc G 0 X 1 ∧ G.Adj 0 1 ∧
    G.dist 0 0 ≠ G.dist 0 1 ∧ Parent G 0 0 1 ∧ G.dist 1 0 = G.dist 1 1 + 1 := by
  intro G X
  have con : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases e : u = v
    · exact e ▸ Reachable.refl _
    exact ((top_adj _ _).mpr e).reachable
  have ed : G.Adj 0 1 := (top_adj _ _).mpr (by decide)
  have bd : Bound G 2 := by
    intro v Y h
    have s : Y ⊆ univ.erase v :=
      fun a ha => mem_erase.mpr ⟨(h a ha).ne.symm,mem_univ _⟩
    exact (card_le_card s).trans (by simp)
  have sharp : ¬Bound G 1 := by
    intro b
    have c := b 0 {1,2} (by
      intro y hy
      apply (top_adj _ _).mpr
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> decide)
    exact (by decide : ¬ (#({1,2} : Finset (Fin 3)) ≤ 1)) c
  have S : Star G 0 X := by
    refine ⟨by simp [X],fun _ => con _ _,?_⟩
    intro u v hv b
    by_cases a : u = 0
    · simp [a,X]
    by_cases c : u = v
    · exact c.symm ▸ hv
    have d : G.dist 0 v ≤ 1 := by
      by_cases n : (0 : Fin 3) = v
      · rw [← n,dist_self]; decide
      exact (dist_top_of_ne n).le
    have := b.strict c
    have := b.1.pos_dist_of_ne (Ne.symm a)
    omega
  have eq : desc G 0 X 1 = {1} := by
    ext u
    rw [mem_desc,mem_singleton]
    constructor
    · rintro ⟨h,b⟩
      rcases mem_insert.mp h with rfl | a
      · exact ((show (0 : Fin 3) ≠ 1 by decide) (loop.mp b)).elim
      exact mem_singleton.mp a
    · rintro rfl
      exact ⟨by simp [X],Bet.last ed.reachable⟩
  have d := dist_eq_one_iff_adj.mpr ed
  refine ⟨con,clique_geo,bd,sharp,by decide,S,S.root,fun h => (mem_sdiff.mp h.root).2 (claim17 S S.root).root,?_,?_,?_,ed,?_,⟨ed,?_⟩,?_⟩
  · unfold Split; rw [eq]; decide
  · rw [eq]; decide
  · rw [eq]; decide
  · rw [dist_self,d]; decide
  · rw [dist_self,d]
  · rw [dist_self,dist_eq_one_iff_adj.mpr ed.symm]

end
end Oracle
