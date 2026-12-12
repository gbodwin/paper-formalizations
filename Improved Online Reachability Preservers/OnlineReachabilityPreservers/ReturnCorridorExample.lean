import OnlineReachabilityPreservers.ReturnCorridorGap
import OnlineReachabilityPreservers.RainbowListSearch

/-! A pair of four-point parents with returns across the two cuts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Corridor.Example
open SourceAudit
abbrev V := Fin 16
abbrev I := Fin 14
local instance decidableBefore {J : Type} (f : J → List V) (i : J) (x y : V) :
    Decidable (SourceAudit.BeforeIn f i x y) := by unfold SourceAudit.BeforeIn; infer_instance

def rows : I → List V :=
  ![[0,1,2,3],[4,5,6,7],[0,8],[8,6],[5,9],[9,2],[7,10],[10,11],
    [11,12],[12,4],[3,13],[13,14],[14,15],[15,1]]

def pieces : Fin 16 → List V :=
  ![[0,1],[2,3],[4,5],[6,7],[0,8],[8,6],[5,9],[9,2],[7,10],[10,11],
    [11,12],[12,4],[3,13],[13,14],[14,15],[15,1]]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 3000

theorem split : (∀ i, (rows i).Nodup) ∧
    pieces 0 ++ pieces 1 = rows 0 ∧ pieces 2 ++ pieces 3 = rows 1 ∧
    (∀ i : Fin 12, pieces ⟨i.val+4,by omega⟩ = rows ⟨i.val+2,by omega⟩) ∧
    (∀ i, (pieces i).length = 2) := by decide

/-- The two midpoint splits create a bridge of size sixteen. -/
theorem bridge : Nonempty (Bridge (SourceAudit.BeforeIn pieces) 14) := by
  let vs : Fin 16 → V := ![0,8,6,7,10,11,12,4,5,9,2,3,13,14,15,1]
  let es : Fin 15 → Fin 16 := ![4,5,3,8,9,10,11,2,6,7,1,12,13,14,15]
  have nv : ∀ i j, vs i = vs j → i = j := by decide
  have ne : ∀ i j, es i = es j → i = j := by decide
  have away : ∀ i, (0 : Fin 16) ≠ es i := by decide
  have next : ∀ i, SourceAudit.BeforeIn pieces (es i) (vs i.castSucc) (vs i.succ) := by decide
  exact ⟨⟨vs,es,0,fun {_ _} => nv _ _,fun {_ _} => ne _ _,away,by decide,next⟩⟩

def allowed (P : I) := (List.finRange 14).filter fun i => decide (i ≠ P)
private theorem search : ∀ (fuel row : I) (x y : V), SourceAudit.BeforeIn rows row x y →
    rainbowSearch rows fuel.val (allowed row) x y = false := by
  decide +kernel

theorem free (k : ℕ) : BridgeFree (SourceAudit.BeforeIn rows) k :=
  fun d _ => isEmpty_bridge_of_rainbowSearch rows search d

end OnlineReachabilityPreservers.Detour.Corridor.Example
