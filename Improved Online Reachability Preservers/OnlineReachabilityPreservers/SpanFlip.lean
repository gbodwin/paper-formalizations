import OnlineReachabilityPreservers.SpanRoute

/-! A crossing with g+3 internal steps permits reversing any selected
step while avoiding a specified different active path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Detour Finset
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T)

theorem flip {i j : ℕ} (il : i < w.l) (jl : j < w.l) (ne : w.r i ≠ w.r j)
    (trigger : ∃ P x, x ∈ T P ∧ Cross rows W P x (g+3)) :
    ∃ u, Route rows (w.v (i+1)) (w.v i) u ∧ w.r j ∉ u ∧ u.length ≤ g+4 := by
  obtain ⟨P,x,mem,cross⟩ := trigger
  obtain ⟨y,u,path,_,_,len,on,lt,inactive⟩ :=
    w.supply P x mem (g+3) (by omega) cross _ _ (w.hit i il)
  rw [← w.same i il] at lt
  have step : SourceAudit.BeforeIn rows (w.r i) y (w.v i) :=
    ⟨on,(w.step i il).1,lt_of_not_ge fun le => lt.not_ge (Nat.div_le_div_right le)⟩
  refine ⟨_,path.append (.single step),?_,by simp only [List.length_append,List.length_singleton]; omega⟩
  intro m
  rcases List.mem_append.mp m with a|a
  · have live := w.hit j jl
    rw [inactive _ a] at live
    exact notMem_empty _ live
  exact ne (List.mem_singleton.mp a).symm

end OnlineReachabilityPreservers.Span.Trace
