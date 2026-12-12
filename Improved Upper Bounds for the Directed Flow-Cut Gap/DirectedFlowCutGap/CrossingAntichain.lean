import DirectedFlowCutGap.RealProtectedPrice

/-! Crossing arcs with tails in one component point to mutually
incomparable vertices. The comparison may use the original graph
of protected arcs before greedy reduction. -/
namespace DirectedFlowCutGap.CrossingAntichain
open ProtectedForest (Goes widen)
open ForbiddenReach (keep)
open ForbiddenComponents (paths same compose root inside internal reroute)
open ForbiddenReduction (reduce reduce_spec)
open ForbiddenCrossings (crossing)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge)
variable {n : ℕ} {A : Adjacency n} {B : Finset (Edge n)} {e d : Edge n}

theorem avoid {G : Digraph (Fin n)} {s t : Fin n} {R : Finset (Edge n)}
    (walk : Goes (keep G R) s t) (blocked : ¬ Goes (keep G R) s e.1) :
    Goes (keep G (R.erase e)) s t := by
  obtain ⟨p⟩ := walk
  induction p with
  | refl => exact ⟨.refl _⟩
  | @cons u v _ arc _ ih =>
    have ne : (u,v) ≠ e := fun eq => blocked (by rw [← eq]; exact ⟨.refl _⟩)
    obtain ⟨rest⟩ := ih (fun h => blocked (compose ⟨.cons arc (.refl _)⟩ h))
    exact ⟨.cons ⟨arc.1,Finset.mem_erase.mpr ⟨ne,arc.2⟩⟩ rest⟩

noncomputable section
open Classical

def rep (A : Adjacency n) (B : Finset (Edge n)) := root (keep (graph A) (reduce A B))

theorem actual (he : e ∈ crossing A B) : (keep (graph A) (reduce A B)).Adj e.1 e.2 := by
  have h := (Finset.mem_sdiff.mp he).1
  have arc := (Finset.mem_inter.mp ((reduce_spec A B).1 h)).2
  exact ⟨(mem_graphEdges ..).mp arc,h⟩

theorem different (he : e ∈ crossing A B) : rep A B e.1 ≠ rep A B e.2 := by
  obtain ⟨member,outside⟩ := Finset.mem_sdiff.mp he
  exact fun h => outside (Finset.mem_filter.mpr ⟨member,h⟩)

theorem antichain (hd : d ∈ crossing A B) (he : e ∈ crossing A B) (ne : d ≠ e)
    (eq : rep A B d.1 = rep A B e.1) :
    ¬ Goes (keep (graph A) B) d.2 e.2 := by
  intro reaches
  let G := graph A
  let R := reduce A B
  let F := keep G R
  have step : Goes F d.1 d.2 := ⟨.cons (actual hd) (.refl _)⟩
  have r : Goes F e.1 d.1 := compose (paths F e.1).1 (by
    change Goes F (rep A B e.1) d.1
    rw [← eq]
    exact (paths F d.1).2)
  have back : Goes F d.1 e.1 := compose (paths F d.1).1 (by
    change Goes F (rep A B d.1) e.1
    rw [eq]
    exact (paths F e.1).2)
  have route : Goes (keep G (R.erase e)) e.1 d.1 := by
    apply widen (B:=inside G R) _ (internal r back)
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun sameEdge =>
      (Finset.mem_sdiff.mp he).2 (sameEdge ▸ hf),(Finset.mem_filter.mp hf).1⟩
  have rest : Goes (keep G (R.erase e)) d.2 e.2 :=
    avoid (reroute (reduce_spec A B).2 reaches)
      (fun rev => different hd (same step (compose rev r)))
  have one : Goes (keep G (R.erase e)) d.1 d.2 :=
    ⟨.cons ⟨(actual hd).1,Finset.mem_erase.mpr ⟨ne,(actual hd).2⟩⟩ (.refl _)⟩
  exact MinimalForbiddenCover.needed A (B ∩ RationalExactEdgeOracle.arcSet A)
    (RetainedTapeInput.allPairs n) e (RetainedTapeInput.mem_allPairs ..) (actual he).2
    (compose route (compose one rest))

end
end DirectedFlowCutGap.CrossingAntichain
