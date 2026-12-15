import OnlineReachabilityPreservers.SummitFull
import OnlineReachabilityPreservers.ZoneBerylMaximum

/-! A prefix of a return cannot get ahead of a competing start on the same row. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {a : Fin p} {u t : Fin n}

theorem split_at_row {s : List (Fin p)} (r : Route rows w x (l ++ i :: s)) :
    ∃ t v, Before rows i t v ∧ Route rows w t l ∧ Route rows v x s := by
  induction l generalizing w with
  | nil =>
    cases r with
    | cons step tail => exact ⟨_,_,step,.nil _,tail⟩
  | cons j l ih =>
    cases r with
    | cons step tail =>
      obtain ⟨t,v,cmp,left,right⟩ := ih tail
      exact ⟨t,v,cmp,.cons step left,right⟩

theorem shorten (free : BridgeFree (Before rows) (h+5))
    (ret : Route rows w x l) (nd : l.Nodup) (off : a ∉ l) (size : l.length ≤ h)
    (start : x = u ∨ Before rows a x u) (uw : Before rows a u w)
    (uy : Before rows i u y) :
    ∃ s, Route rows w y s ∧ s.Nodup ∧ s.length ≤ h+2 ∧ ∀ r ∈ s, r = a ∨ r = i ∨ r ∈ l := by
  by_cases hit : i ∈ l
  · obtain ⟨f,g,rfl⟩ := List.append_of_mem hit
    obtain ⟨t,v,tv,pre,_⟩ := split_at_row ret
    have part : f.Nodup := (List.nodup_append.mp nd).1
    have absent : i ∉ f := fun m => (List.nodup_append.mp nd).2.2 _ m _ (by simp) rfl
    simp only [List.length_append,List.length_cons] at size
    simp only [List.mem_append,List.mem_cons,not_or] at off
    have ty : Before rows i t y := by
      by_cases eq : u = t
      · exact eq ▸ uy
      rcases listBefore_total (paths := rows) uy.1 tv.1 eq with e|e
      · exact ((Route.cons uw pre).forbidden (List.nodup_cons.mpr ⟨off.1,part⟩)
          (by simp [absent,Ne.symm off.2.1]) e (by simp;omega) free).elim
      exact Interior.trans e uy
    refine ⟨f ++ [i],pre.append (.single ty),List.nodup_append_comm.mpr
      (List.nodup_cons.mpr ⟨absent,part⟩),by simp;omega,?_⟩
    intro r m
    exact .inr (.inr (by simp at m ⊢;tauto))
  have jump (step : Before rows i x y) :
      ∃ s, Route rows w y s ∧ s.Nodup ∧ s.length ≤ h+2 ∧ ∀ r ∈ s, r = a ∨ r = i ∨ r ∈ l := by
    refine ⟨l ++ [i],ret.append (.single step),List.nodup_append_comm.mpr
      (List.nodup_cons.mpr ⟨hit,nd⟩),by simp;omega,?_⟩
    intro r m
    simp at m ⊢
    tauto
  rcases start with eq|xu
  · exact jump (eq.symm ▸ uy)
  by_cases same : a = i
  · exact jump (Interior.trans (same ▸ xu) uy)
  refine ⟨l ++ [a,i],ret.append (.cons xu (.single uy)),List.nodup_append_comm.mpr
    (List.nodup_cons.mpr ⟨by simp [off,same],List.nodup_cons.mpr ⟨hit,nd⟩⟩),by simp;omega,?_⟩
  intro r m
  simp at m ⊢
  tauto

end OnlineReachabilityPreservers.Detour.Citrine
