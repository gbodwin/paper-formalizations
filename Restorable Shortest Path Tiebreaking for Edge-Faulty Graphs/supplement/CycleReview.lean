import RestorableShortestPaths.CycleFourGraph
import RestorableShortestPaths.SymmetricWeights
namespace IndependentReview
open RestorableShortestPaths
theorem symmetric_cycle_failure :
    let G := CycleFour.graph
    ∃ π, Tiebreaking G π ∧ Symmetric G π ∧ Consistent G π ∧
      ∃ e : Arc CycleFour.Vertex, G.adj e.1 e.2 ∧ ∃ s t, s ≠ t ∧
        Reach (G.delete e) s t ∧ ¬Restores G π e s t := by
  classical
  let G := CycleFour.graph
  let E := (Finset.univ : Finset (Arc CycleFour.Vertex)).toList
  let w := fun _ : Arc CycleFour.Vertex => (0 : ℤ)
  have he : Covers G E := fun {s t} _ => ⟨(s,t),by simp [E],Or.inl rfl⟩
  have free (p : RestorableShortestPaths.Route CycleFour.Vertex) : cost w p = 0 := by
    induction p with
    | nil => rfl
    | cons a p ih => rw [cost_cons,ih];exact zero_add _
  obtain ⟨ρ,_,hr,_,hc,hs⟩ := SymmetricWeights.family G E he 0 le_rfl w
    (fun _ => le_rfl) (fun _ => rfl) (fun {_ _ p} _ _ => (free p).le) 0
  have hv : Valid G [] := by simp [Valid]
  have tb : Tiebreaking G (ρ []) := hr [] hv le_rfl
  have sym : Symmetric G (ρ []) := hs [] hv le_rfl
  obtain ⟨e,ha,s,t,hreach,fail⟩ := CycleFour.theorem37_graph (ρ []) tb sym
  refine ⟨ρ [],tb,sym,hc [] hv le_rfl,e,ha,s,t,?_,hreach,fail⟩
  intro eq
  subst t
  have reach : Reach G s s := (Walk.nil _).reach
  apply fail
  refine ⟨s,reach,reach,?_⟩
  rw [(tb.hit reach).eq_nil]
  exact .nil _
#print axioms symmetric_cycle_failure
end IndependentReview
