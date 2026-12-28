import RestorableShortestPaths.SymmetricObstruction
import RestorableShortestPaths.CorePreserver
import Mathlib.Tactic.ByContra

/-! Appendix A on the graph, failure and choice types used in Theorem 2. -/

namespace RestorableShortestPaths.CycleFour

def graph : Graph Vertex where
  adj s t := t=step s true ∨ t=step s false
  symm := (by decide : ∀ s t : Vertex, (t=step s true ∨ t=step s false) →
    (s=step t true ∨ s=step t false)) _ _
  loopless := (by decide : ∀ s : Vertex, ¬(s=step s true ∨ s=step s false)) _

private def direction (a : Arc Vertex) : Bool := decide (a.2=step a.1 true)

private def arcs (s : Vertex) : Route → RestorableShortestPaths.Route Vertex
  | [] => []
  | d::p => (s,step s d)::arcs (step s d) p

private def directions (p : RestorableShortestPaths.Route Vertex) : Route := p.map direction

private theorem arc_walk (s : Vertex) (p : Route) : Walk graph s (finish s p) (arcs s p) := by
  induction p generalizing s with
  | nil => exact .nil _
  | cons d p ih => exact .cons (by cases d <;> first | exact Or.inl rfl | exact Or.inr rfl) (ih _)

private theorem arc_length (s : Vertex) (p : Route) : (arcs s p).length=p.length := by
  induction p generalizing s with
  | nil => rfl
  | cons d p ih => simp [arcs,ih]

private theorem arc_decode {s t : Vertex} {p : RestorableShortestPaths.Route Vertex}
    (hw : Walk graph s t p) : arcs s (directions p)=p ∧ finish s (directions p)=t := by
  induction hw with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s v t p he _ ih =>
    have ds := (by decide : ∀ s v : Vertex, (v=step s true ∨ v=step s false) →
      step s (direction (s,v))=v) s v he
    simp only [directions,List.map_cons,arcs,finish,List.foldl_cons,ds]
    exact ⟨congrArg _ ih.1,ih.2⟩

private theorem dir_rev {s t : Vertex} {p : RestorableShortestPaths.Route Vertex}
    (hw : Walk graph s t p) : directions (rev p)=reverse (directions p) := by
  induction hw with
  | nil => rfl
  | @cons s v t p he _ ih =>
    have ds := (by decide : ∀ s v : Vertex, (v=step s true ∨ v=step s false) →
      direction (v,s) = !(direction (s,v))) s v he
    simpa only [rev_cons,directions,List.map_append,List.map_cons,List.map_nil,Prod.swap_prod_mk,
      reverse,List.reverse_cons,ds] using congrArg (· ++ [!(direction (s,v))]) ih

private theorem avoiding (a b s : Vertex) (p : Route) :
    avoids a b s p = true ↔ Walk (graph.delete (a,b)) s (finish s p) (arcs s p) := by
  induction p generalizing s with
  | nil => exact ⟨fun _ => .nil _,fun _ => rfl⟩
  | cons d p ih =>
    have stepok : graph.adj s (step s d) := by cases d <;> first | exact Or.inl rfl | exact Or.inr rfl
    have equiv := (by unfold SameEdge; decide : ∀ a b s : Vertex, ∀ d : Bool,
      (!((s == a && step s d == b) || (s == b && step s d == a)))=true ↔
        ¬SameEdge (a,b) (s,step s d)) a b s d
    simp only [avoids,Bool.and_eq_true,equiv,ih]
    exact ⟨fun ⟨he,hw⟩ => .cons ⟨stepok,he⟩ hw,fun h => ⟨h.uncons.2.1.2,h.uncons.2.2⟩⟩

private theorem connected (s t : Vertex) : Reach graph s t := by
  obtain ⟨p,h⟩ := (by decide : ∀ s t : Vertex,
    ∃ p ∈ [[],[true],[false],[true,true]], finish s p=t) s t
  exact ⟨_,h.2 ▸ arc_walk s p⟩

/-- Every symmetric pre-fault scheme fails on a reachable pair after a legal deletion. -/
theorem theorem37_graph (π : Scheme Vertex) (hπ : Tiebreaking graph π)
    (sym : RestorableShortestPaths.Symmetric graph π) :
    ∃ e : Arc Vertex, graph.adj e.1 e.2 ∧ ∃ s t, Reach (graph.delete e) s t ∧
      ¬Restores graph π e s t := by
  classical
  by_contra! all
  let code : Choices := fun s t => directions (π s t)
  have pick (s t : Vertex) := hπ.hit (connected s t)
  have hs (s t : Vertex) : Shortest s t (code s t) := by
    refine ⟨(arc_decode (pick s t).walk).2,?_⟩
    intro q hq
    have h := (pick s t).min _ (hq ▸ arc_walk s q)
    simpa only [code,directions,List.length_map,arc_length] using h
  have sym' : Symmetric code := by
    intro s t
    change directions (π t s)=reverse (directions (π s t))
    rw [sym t s (connected t s),dir_rev (pick s t).walk]
  apply theorem37 code hs sym'
  intro a b s t adj hit
  obtain ⟨p,hp,hav⟩ := hit
  obtain ⟨x,_,_,sh⟩ := all (a,b) adj s t ⟨_,hp ▸ (avoiding a b s p).mp hav⟩
  let r := π s x ++ rev (π t x)
  have uncut : Walk graph s t r := sh.walk.mono (fun h => h.1)
  have decode := arc_decode uncut
  have word : directions r = code s x ++ reverse (code t x) := by
    exact (List.map_append ..).trans (congrArg _ (dir_rev (pick t x).walk))
  refine ⟨x,?_⟩
  dsimp only
  rw [←word]
  refine ⟨decode.2,(avoiding _ _ _ _).mpr (by rw [decode.1,decode.2];exact sh.walk),?_⟩
  intro q hq ha
  have h := sh.min _ (hq ▸ (avoiding a b s q).mp ha)
  simpa only [directions,List.length_map,arc_length,r] using h

end RestorableShortestPaths.CycleFour
