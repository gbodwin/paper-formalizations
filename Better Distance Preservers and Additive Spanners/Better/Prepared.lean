import Better.Deficit
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {P : Ledger V} {W : OrderPlan I}

theorem Generated.finish (run : Generated I W P) (hb : 0 < b) (hz : 0 < Z)
    (pre : Prepared I W.key) (doneP : ∀ x y, Ready I P x y) :
    ∃ J : SimpleGraph V, Spans G J (ErrorBound b D F) ∧
      J.edgeSet.ncard ≤ (1+(K+6)*E)*(4^a*Fintype.card V) := by
  obtain ⟨L,le,cost,pay⟩ := run.realize hb hz pre
  let J := H ⊔ L
  have ij : H ≤ J := le_sup_left
  have lj : L ≤ J := le_sup_right
  have realized (c) (p) (h : p ∈ P c) : J.edist p.1 p.2 ≤ G.edist p.1 p.2 :=
    (SimpleGraph.edist_anti lj).trans (pay c p h)
  refine ⟨J,?_,?_⟩
  · apply lemma_nineteen (B := I.B) (D := radiusCost b D) (A := allowance b D F)
      (sup_le I.sub le)
    · intro c r hc u v hu hv
      exact (SimpleGraph.edist_anti ij).trans (I.guardB c r hc u v hu hv)
    · intro c r hc x hx y hy
      exact (SimpleGraph.edist_anti ij).trans (I.cheapB c r hc x hx y hy)
    intro x y fx fy
    by_cases hr : G.Reachable x y
    · obtain ⟨w,e⟩ := hr.exists_walk_length_eq_edist
      have p := doneP x y fx fy w.length e.symm
      rw [← e,← Nat.cast_add]
      exact p.realize ij realized
    rw [SimpleGraph.edist_eq_top_of_not_reachable hr,top_add]
    exact le_top
  · unfold J
    rw [SimpleGraph.edgeSet_sup]
    apply (Set.ncard_union_le _ _).trans
    exact (Nat.add_le_add I.size cost).trans (by ring_nf; exact le_rfl)

/-- For any initialized state that passes the static test, processing in
priority order realizes the advertised budget without an exact-preserver
oracle. Every permitted path and segment choice in such a run works. -/
theorem prepared_spanner (I : Initial G H a b D E K F Q₀ Z) (key : V → ℕ)
    (hb : 0 < b) (hz : 0 < Z) (pre : Prepared I key) :
    ∃ J : SimpleGraph V, Spans G J (ErrorBound b D F) ∧
      J.edgeSet.ncard ≤ (1+(K+6)*E)*(4^a*Fintype.card V) := by
  obtain ⟨plan,eq⟩ := plan_for I key
  obtain ⟨P,run,doneP⟩ := generated_completion I plan hb univ
  exact run.finish hb hz (by rwa [eq]) (fun x y => doneP (x,y) (mem_univ _))
end Better.Balls
