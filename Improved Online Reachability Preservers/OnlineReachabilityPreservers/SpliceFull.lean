import OnlineReachabilityPreservers.SpliceShort
import OnlineReachabilityPreservers.FullReturnRadius
import OnlineReachabilityPreservers.DetourCycles

/-! The full exclusion test allows one more level at the same return radius. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
local notation "Before" => SourceAudit.BeforeIn

theorem Safe.full {I J V : Type*} [LinearOrder I] [DecidableEq V]
    {rows : I → List V} {pieces : J → List V} {h : ℕ} {parent : J → I}
    (safe : Safe rows pieces parent h)
    (simple : ∀ r, (rows r).Nodup) (sub : ∀ j, (pieces j).Sublist (rows (parent j)))
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (large : 2 ≤ h) (free : BridgeFree (Before rows) (h+5)) :
    BridgeFree (Before pieces) (h+5) := by
  have pass {i x y} (step : Before pieces i x y) : Before rows (parent i) x y :=
    listBefore_of_sublist (paths := rows ∘ parent) (simple _) (sub i) step
  refine fullBridgeFree_of_short_parent_returns parent (fun {_ _ _} => pass)
    (fun {_ _ _} => disjoint) ?_ free (by omega)
  intro i j d ne same small v a other inj left right backward along
  have r := Route.of_fin v (parent ∘ a) (fun t => pass (along t))
  refine ne (safe same left right backward r (List.nodup_ofFn.mpr inj) ?_ ?_)
  · intro hit
    obtain ⟨t,e⟩ := List.mem_ofFn.mp hit
    exact other t e.symm
  rw [List.length_ofFn]
  omega

end OnlineReachabilityPreservers.Detour.Splice
