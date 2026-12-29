import Better.RimRun
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q₀ Z : ℕ}
  {I : Initial G H a b D E K F Q₀ Z} {c : V} {P : Ledger V}
  {W : OrderPlan I}

theorem Generated.realize_outer (run : Generated I W P) (hb : 0 < b) (hz : 0 < Z)
    (outer : Outer I P) (ready : ∀ c ∈ I.C, LowDeficit I c ∨ Gate I c) :
    ∃ L ≤ G, L.edgeSet.ncard ≤ 6*E*(4^a*Fintype.card V) ∧
      ∀ c, ∀ p ∈ P c, L.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  classical
  have ex (c : V) : ∃ J ≤ G, J.edgeSet.ncard ≤ 6*E*(I.region c).card ∧
      ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
    by_cases hc : c ∈ I.C
    · rcases ready c hc with low|gate
      · exact run.replace_few (run.few hb hz low)
      obtain ⟨J,sub,cost,paid⟩ := run.pay_rim outer gate
      exact ⟨J,sub,cost.trans (Nat.mul_le_mul_right _ (by omega)),paid⟩
    exact ⟨⊥,bot_le,by simp,fun p hp => False.elim (hc (run.valid c p hp).1)⟩
  choose J sub size paid using ex
  refine ⟨⨆ c ∈ I.C, J c,iSup₂_le (fun c _ => sub c),?_,?_⟩
  · apply (union_bound I.C J).trans
    apply le_trans _ (Nat.mul_le_mul_left (6*E) I.mass)
    rw [mul_sum]
    exact sum_le_sum (fun c _ => size c)
  intro c p hp
  have inc : J c ≤ ⨆ d ∈ I.C, J d := le_iSup₂_of_le c (run.valid c p hp).1 le_rfl
  exact (SimpleGraph.edist_anti inc).trans (paid c p hp)

/-- Mixed covers use one further diameter for the repaired suffix.
In the all-large case there are no endpoint excursions. -/
theorem rim_spanner (I : Initial G H a b D E K F Q₀ Z) (hb : 0 < b) (hz : 0 < Z)
    (ready : ∀ c ∈ I.C, LowDeficit I c ∨ Gate I c) :
    ∃ J : SimpleGraph V, Spans G J (ErrorBound b D F + radiusCost b D) ∧
      (I.B = ∅ → Spans G J (ErrorBound b D F)) ∧
      J.edgeSet.ncard ≤ (1+(K+6)*E)*(4^a*Fintype.card V) := by
  obtain ⟨plan,tied⟩ := plan_for I (fun _ => 0)
  obtain ⟨P,run,outer,doneP⟩ := rim_completion I plan tied hb univ
  obtain ⟨L,le,cost,pay⟩ := run.realize_outer hb hz outer ready
  let J := H ⊔ L
  have ij : H ≤ J := le_sup_left
  have lj : L ≤ J := le_sup_right
  have realized (c) (p) (h : p ∈ P c) : J.edist p.1 p.2 ≤ G.edist p.1 p.2 :=
    (SimpleGraph.edist_anti lj).trans (pay c p h)
  have served (x y) (fx : Free G I.B x) (fy : Free G I.B y) :
      J.edist x y ≤ G.edist x y + ↑(allowance b D F + radiusCost b D) := by
    by_cases hr : G.Reachable x y
    · obtain ⟨w,e⟩ := hr.exists_walk_length_eq_edist
      have p := doneP (x,y) (mem_univ _) fx fy w.length e.symm
      rw [← e,← Nat.cast_add,← add_assoc]
      exact p.realize ij realized
    rw [SimpleGraph.edist_eq_top_of_not_reachable hr,top_add]
    exact le_top
  refine ⟨J,?_,?_,?_⟩
  · unfold ErrorBound
    rw [add_assoc]
    apply lemma_nineteen (B := I.B) (D := radiusCost b D)
      (A := allowance b D F + radiusCost b D) (sup_le I.sub le) _ _ served
    · intro c r hc u v hu hv
      exact (SimpleGraph.edist_anti ij).trans (I.guardB c r hc u v hu hv)
    · intro c r hc x hx y hy
      exact (SimpleGraph.edist_anti ij).trans (I.cheapB c r hc x hx y hy)
  · intro empty
    have free (x : V) : Free G I.B x := by simp [Free,empty]
    refine ⟨sup_le I.sub le,fun x y => (served x y (free x) (free y)).trans
      (add_le_add le_rfl (ENat.natCast_le_natCast.mpr ?_))⟩
    unfold ErrorBound
    omega
  · unfold J
    rw [SimpleGraph.edgeSet_sup]
    apply (Set.ncard_union_le _ _).trans
    exact (Nat.add_le_add I.size cost).trans (by ring_nf; exact le_rfl)

end Better.Balls
