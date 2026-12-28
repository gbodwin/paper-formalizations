import LowerChecks

/-! Independent tests. These use only the frozen declarations. -/
namespace IndependentAudit.Probes27
open RestorableShortestPaths DirectedLayer AppendixTree AppendixTree.Lower Comb SymmetricWeights
variable {ds : List Nat} {σ χ : Nat}

theorem overlay_is_union {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {f : Nat}
    {ρ : Family V} (hr : RPTS G f ρ) (hc : FamilyConsistent G f ρ)
    (S : Finset V) (x y : V) :
    (x,y) ∈ overlay G ρ f S ↔ ∃ s ∈ S, ∃ t F, Valid G F ∧ F.length ≤ f ∧
      Reach (G.without F) s t ∧ (x,y) ∈ ρ F s t := by
  rw [mem_overlay]
  constructor
  · rintro ⟨s,hs,F,hv,hb,hj,he⟩
    exact ⟨s,hs,y,F,hv,hb,hj,he.mem⟩
  · rintro ⟨s,hs,t,F,hv,hb,hj,he⟩
    exact Pred.of_arc hc hs hv hb ((hr F hv hb).hit hj).walk he

theorem two_budgets (i : Fin σ) (p : Leaf ds) :
    let U := (failures p).map (arcIn (χ := χ) i)
    let D := directedFaults (χ := χ) i p
    Valid (graph ds σ χ) U ∧ Legal (graph ds σ χ) level D ∧
    (U.toFinset.image undirected).card ≤ ds.length ∧
    D.toFinset.card ≤ ds.length ∧
    (∀ a ∈ D, a.swap ∉ D) := by
  intro U D
  have hU : U.length ≤ ds.length := by simpa [U,failures] using actual_fault_budget p
  have hD : D.length ≤ ds.length := by simpa [D,directedFaults,failures] using actual_fault_budget p
  have hd := directed_legal (χ := χ) i p
  exact ⟨lift_valid _ _ (failures_valid p),hd,
    Finset.card_image_le.trans (U.toFinset_card_le.trans hU), D.toFinset_card_le.trans hD,
    fun a ha hb => nonswap (hd.2 _ ha) (hd.2 _ hb)⟩

theorem no_cross (i j : Fin σ) (p : Leaf ds) (x : Fin χ) (hj : j ≠ i)
    {r : Route (Point ds σ χ)}
    (hr : Shortest ((graph ds σ χ).without ((failures p).map (arcIn i)))
      (inside i (root p)) (outside x) r) (z : Vertex ds) :
    inside j z ∉ vertices (outside x) r := by
  have hq := toTarget_short i p x
  have len := le_antisymm (hq.min _ hr.walk) (hr.min _ hq.walk)
  obtain ⟨v,q,_,_,eq⟩ := tight r hr.walk (by simpa [target_length] using len)
  simp [eq,vertices,arcIn,inside,outside,hj,Ne.symm hj,Function.comp_def]

/- Two different copies have equal bridge penalties. The two noncritical
shortest walks between distinct outside vertices in K₂,₂ need refinement. -/
abbrev V := Point [] 2 2
def G := graph [] 2 2
def c (i : Fin 2) : V := inside i (tip .stop)
def via (i : Fin 2) : Route V := [(outside 0,c i),(c i,outside 1)]

theorem minimal (i : Fin 2) : Shortest G (outside 0) (outside 1) (via i) := by
  have he (x : Fin 2) : G.adj (c i) (outside x) := by
    change (tip (.stop : Leaf [])).val.reverse ∈ terminals []
    simpa using (terminal_iff.mpr ⟨.stop,rfl⟩ : (.stop : Leaf []).word ∈ terminals [])
  refine ⟨.cons (G.symm (he 0)) (.single (he 1)),?_⟩
  intro q hq
  cases q with
  | nil => exact (show (0 : Fin 2) ≠ 1 by decide) (Sum.inr.inj hq.nil_eq) |>.elim
  | cons a q =>
    obtain ⟨u,v⟩ := a
    obtain ⟨rfl,hadj,ht⟩ := hq.uncons
    cases q with
    | nil => obtain rfl := ht.nil_eq; exact False.elim hadj
    | cons => simp [via]

theorem real_tie (E : Route V) (hE : Covers G E) (M : Int) :
    (via 0).length = (via 1).length ∧
    cost penalty (via 0) = cost penalty (via 1) ∧
    cost (weights M penalty E) (via 0) ≠ cost (weights M penalty E) (via 1) ∧
    (∀ i, cost (weights M penalty E) (rev (via i)) = cost (weights M penalty E) (via i)) := by
  refine ⟨rfl,rfl,?_,fun i => reverse_cost ?_ _⟩
  · intro h
    rw [weight_cost,weight_cost] at h
    have eq : coarse M penalty (via 0) = coarse M penalty (via 1) := rfl
    rw [eq] at h
    have same := separate hE (minimal 0).simple (minimal 1).simple
      (minimal 0).walk (minimal 1).walk (add_left_cancel h)
    have he := congrArg (fun l : Route V => l.head?) same
    simp [via,c,inside] at he
  · intro a
    simp [weights,tie,pen_sym,tag_swap]

#guard (widths 2 2) == [4,2]
#guard (Leaf.stop).faults.length == 0
#guard (Leaf.branch (3 : Fin 4) (.branch (1 : Fin 2) .stop)).faults.length == 0
#guard (Leaf.branch (2 : Fin 4) (.branch (0 : Fin 2) .stop)).faults.length == 2
#guard (Leaf.branch (2 : Fin 4) (.branch (1 : Fin 2) .stop)).rank == 5

end IndependentAudit.Probes27
