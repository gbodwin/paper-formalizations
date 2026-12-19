import OnlineReachabilityPreservers.DetourRoute

/-! First contact of two lists of path labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fold
open Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {x y : V}
  {a b : List I} {i : I}

theorem contact (a b : List I) : List.Disjoint a b ∨
    ∃ l i r u v, a = l ++ i :: r ∧ b = u ++ i :: v ∧ List.Disjoint l b := by
  classical
  induction a with
  | nil => exact .inl (by simp)
  | cons j a ih =>
    by_cases on : j ∈ b
    · obtain ⟨u,v,eq⟩ := List.append_of_mem on
      exact .inr ⟨[],j,a,u,v,rfl,eq,by simp⟩
    rcases ih with h|⟨l,i,r,u,v,eq,f,off⟩
    · exact .inl (List.disjoint_cons_left.mpr ⟨on,h⟩)
    exact .inr ⟨j::l,i,r,u,v,by rw [eq];rfl,f,List.disjoint_cons_left.mpr ⟨on,off⟩⟩

theorem parts (w : Route rows x y (a ++ i :: b)) :
    ∃ s t, Route rows x s a ∧ Before rows i s t ∧ Route rows t y b := by
  induction a generalizing x with
  | nil =>
    cases w with
    | cons h q => exact ⟨_,_,.nil _,h,q⟩
  | cons j a ih =>
    cases w with
    | cons h q =>
      obtain ⟨s,t,u,v,r⟩ := ih q
      exact ⟨_,_,.cons h u,v,r⟩

theorem clean : (a ++ b).Nodup ↔ a.Nodup ∧ b.Nodup ∧ List.Disjoint a b := by
  rw [List.nodup_append]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h j f g => h j f j g rfl,fun h _ f _ g eq => h (eq ▸ f) g⟩

end OnlineReachabilityPreservers.Fold
