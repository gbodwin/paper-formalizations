import OnlineReachabilityPreservers.ZigzagOutput
import OnlineReachabilityPreservers.SlenderHalf

/-! Only returns on distinct row labels can interfere with the projection
of a bridge. We can therefore test terminal returns at vertices with
more than one occupied copy using the original row-simple counts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.VertexTrace
open Detour Finset DescendingReturn
local notation "Before" => SourceAudit.BeforeIn

def Safe {I V W : Type*} [DecidableEq W] (copies : I → List W)
    (project : W → V) (cutoff : ℕ) : Prop :=
  ∀ {d : ℕ} (vertex : Fin (d+1) → W) (row : Fin d → I), Function.Injective row →
    d ≤ cutoff → (∀ j, Before copies (row j) (vertex j.castSucc) (vertex j.succ)) →
    project (vertex 0) = project (vertex (Fin.last d)) → vertex 0 = vertex (Fin.last d)

/-- Refine the terminal suffix argument of
`HalfBridgeFree.split_list_vertices_of_noShortSplitReturn` by retaining
the injectivity of the projected arc labels. -/
theorem project_safe {I V W : Type*}
    [LinearOrder I] [DecidableEq V] [DecidableEq W] {paths : I → List V} {copies : I → List W}
    {k : ℕ} (free : HalfBridgeFree (SourceAudit.BeforeIn paths) k)
    (project : W → V)
    (steps : ∀ {i x y}, SourceAudit.BeforeIn copies i x y → SourceAudit.BeforeIn paths i (project x) (project y))
    (safe : Safe copies project (k-3)) :
    HalfBridgeFree (SourceAudit.BeforeIn copies) k := by
  intro d small b earlier
  have lastUnique (i : Fin (d+1)) :
      project (b.vertex i.castSucc) ≠ project (b.vertex (Fin.last (d+1))) := by
    intro same
    have afterFirst : 2 ≤ i.val := by
      by_contra! first
      have cases : i.val = 0 ∨ i.val = 1 := by omega
      rcases cases with zero | one
      · have start : i.castSucc = 0 := Fin.ext zero
        rw [start] at same
        exact listBefore_ne (steps b.riverStep) same
      · have atFirst : i.castSucc = (0 : Fin (d+1)).succ := Fin.ext one
        have parallel := steps (b.arcStep 0)
        rw [← atFirst,same] at parallel
        exact no_parallel_list_steps free (by omega) (b.river_ne_arc 0) (steps b.riverStep) parallel
    let t := d+1-i.val
    have tFit : t ≤ k-3 := by unfold t; omega
    let position (j : Fin (t+1)) : Fin (d+2) := ⟨i.val+j.val,by unfold t at j; omega⟩
    let vertex (j : Fin (t+1)) := b.vertex (position j)
    let rowIndex (j : Fin t) : Fin (d+1) := ⟨i.val+j.val,by unfold t at j; omega⟩
    let row (j : Fin t) := b.arc (rowIndex j)
    have start : position 0 = i.castSucc := Fin.ext (by simp [position])
    have finish : position (Fin.last t) = Fin.last (d+1) := Fin.ext (by simp [position,t])
    have tailSteps (j : Fin t) : SourceAudit.BeforeIn copies (row j) (vertex j.castSucc) (vertex j.succ) := by
      have left : position j.castSucc = (rowIndex j).castSucc := Fin.ext rfl
      have right : position j.succ = (rowIndex j).succ := Fin.ext (by simp [position,rowIndex,Nat.add_assoc])
      simpa only [vertex,row,left,right] using b.arcStep (rowIndex j)
    have sameProjected : project (vertex 0) = project (vertex (Fin.last t)) := by
      simpa only [vertex,start,finish] using same
    have distinct : Function.Injective row := by
      intro j l eq
      have e : rowIndex j = rowIndex l := b.distinctArcs eq
      exact Fin.ext (by have := congrArg Fin.val e; simpa [rowIndex] using this)
    have collides : b.vertex i.castSucc = b.vertex (Fin.last (d+1)) := by
      simpa only [vertex,start,finish] using safe vertex row distinct tFit tailSteps sameProjected
    have equal := congrArg Fin.val (b.distinctVertices collides)
    change i.val = d+1 at equal
    omega
  obtain ⟨j,size,old,river,lastArc⟩ := b.project_vertices_preserving_last project
    (fun {_ _ _} => steps) (fun {_ _ _} step => listBefore_ne step) lastUnique
  apply free (show j+2 ≤ k by omega) old
  simpa only [river,lastArc] using earlier

end OnlineReachabilityPreservers.VertexTrace
