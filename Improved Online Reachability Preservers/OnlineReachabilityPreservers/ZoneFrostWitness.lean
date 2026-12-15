import OnlineReachabilityPreservers.ZoneFrostTrim
import OnlineReachabilityPreservers.ZoneEmberCriterion

/-! When the number of slots is charged to the selected mass, the cost of an upper-degree witness is independent of the number of rank scales. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open Detour RowBand Comparison Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p a g T R M : ℕ} {rows : Family n p}
theorem witness {C H D k : ℕ} {V : Type} [Fintype V] [LinearOrder V]
    {out : Fin p → List V} (hc : 0 < C)
    (ss : ∀ i, (out i).Nodup) (free : HalfBridgeFree (Before out) k)
    (hn : 0 < n) (dense : n ≤ H) (wide : H/n ≤ D)
    (upper : (∑ i, (out i).length) ≤ H)
    (cap : ∀ z, (occurrences (fun i => (out i).toFinset) z).card ≤ D)
    (room : Fintype.card V * D ≤ C * (∑ i, (out i).length)) :
    Ember.One n p k (∑ i, (out i).length) (2*C) := by
  obtain ⟨A,fit,kept,nd,ok,low,high,degree⟩ := trim hc ss free hn dense wide upper cap room
  obtain ⟨simple,yes,mass,deg,_⟩ := relabelListPathsFin_spec (half:=true) (k:=k) kept nd ok
  refine ⟨Fintype.card A,by simpa using fit,Fintype.card (Fin p),by simp,
    relabelListPathsFin kept,simple,yes,?_,?_,?_⟩
  · exact low.trans_eq (congrArg ((2*C)*·) mass.symm)
  · exact mass.le.trans high
  intro v
  rw [deg v]
  exact degree _

end OnlineReachabilityPreservers.RankMesh
