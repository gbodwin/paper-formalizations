import InSupport
import Better.Program
namespace Better.Greedy
open Finset Delete
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {P : Arcs V}

def Final (G H : SimpleGraph V) (P : Arcs V) :=
  H ≤ G ∧ (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
    ∀ J ≤ H, (∀ p ∈ P, J.edist p.1 p.2 = G.edist p.1 p.2) → J = H

theorem execute [DecidableEq V] (es : List (Sym2 V)) (P : Arcs V) :
    Final (graph es.toFinset) (graph (output es P)) P := by
  obtain ⟨sub,pres,kept⟩ := sweep_spec (P := P) (Subset.refl es.toFinset) (fun _ _ => rfl) es
  refine ⟨graph_mono sub,pres,?_⟩
  intro J le dist
  apply le_antisymm le
  intro x y h
  exact kept J le dist x y (List.mem_toFinset.mp (sub h.2)) h

/-- Auxiliary orientations for the proof only. The ambient graph for Short is G. -/
theorem Final.witness (h : Final G H P) :
    ∃ A ⊆ arcs G, H.edgeSet.ncard ≤ A.card ∧
      ∃ R : Routing (arcs G) A P, Nonempty ((e : ↥A) → Label R e) := by
  classical
  have sub : arcs H ⊆ arcs G := by
    rintro ⟨x,y⟩ e
    exact mem_arcs.mpr (h.1 (mem_arcs.mp e))
  have valid : Preserves (arcs G) (arcs H) P := by
    rintro p hp ⟨n,⟨w⟩⟩
    have reach : G.Reachable p.1 p.2 := by
      by_contra bad
      have t := walk_bound (H := G) (fun _ _ e => mem_arcs.mp e) w
      rw [SimpleGraph.edist_eq_top_of_not_reachable bad] at t
      exact ENat.natCast_ne_top n (top_unique t)
    obtain ⟨r⟩ := (paths_iff h.1 P).mp h.2.1 p hp reach
    exact ⟨r.n,r.sh,⟨r.w⟩⟩
  let C := (arcs H).powerset.filter fun A => Preserves (arcs G) A P
  have ok : arcs H ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),valid⟩
  obtain ⟨A,a,minimal⟩ := exists_min_image C card ⟨_,ok⟩
  obtain ⟨inc,pres⟩ := mem_filter.mp a
  have inside := mem_powerset.mp inc
  have irr : Branch.Irredundant G P A := by
    intro B b p
    have m : B ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans b inside),p⟩
    exact (eq_of_subset_of_card_le b (minimal _ m)).symm.subset
  have le := Subset.trans inside sub
  refine ⟨A,le,?_,Branch.support_labels le pres irr⟩
  have rel : Preserves (arcs H) A P := by
    rintro p hp ⟨n,⟨w⟩⟩
    obtain ⟨m,sh,r⟩ := pres p hp ⟨n,⟨w.mono sub⟩⟩
    exact ⟨m,fun _ v => sh (v.mono sub),r⟩
  obtain ⟨J,j,dist,c⟩ := symmetrize_preserver H inside rel
  rwa [h.2.2 J j (fun p hp => (dist p hp).trans (h.2.1 p hp))] at c
end Better.Greedy
