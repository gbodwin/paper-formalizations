import OnlineReachabilityPreservers.DetourHalf
import OnlineReachabilityPreservers.IncidenceShortCycleSplitPreservation

/-! Converting the route certificate to the comparison-cycle formulation. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {h : ℕ}

theorem Route.of_fin {l : ℕ} (v : Fin (l+1) → V) (a : Fin l → I)
    (step : ∀ j, Before rows (a j) (v j.castSucc) (v j.succ)) :
    Route rows (v 0) (v (Fin.last l)) (List.ofFn a) := by
  induction l with
  | zero => rw [List.ofFn_zero]; exact .nil _
  | succ l ih =>
    rw [List.ofFn_succ]
    exact .cons (step 0) (ih (fun j => v j.succ) (fun j => a j.succ) (fun j => step j.succ))

theorem NoCycle.directed [LinearOrder I] (safe : NoCycle rows h) :
    ∀ n, 2 ≤ n → n ≤ h+1 → IsEmpty (DirectedComparisonCycle rows n) := by
  intro n two small
  constructor
  intro c
  have path := Route.of_fin c.vertex c.row c.step
  rw [← c.closed] at path
  obtain ⟨i,u,v,b,step,back,len,nd,off,_⟩ := latest path (List.nodup_ofFn.mpr c.distinctRows)
    (by intro e; have := congrArg List.length e; simp at this; omega)
  rw [List.length_ofFn] at len
  exact safe step back nd off (by omega)

end OnlineReachabilityPreservers.Detour
