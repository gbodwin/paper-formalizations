import OnlineReachabilityPreservers.FoldContact

/-! A common path can be used in the needed direction. Otherwise the
outside segments and a connector would compete with that very path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fold
open Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {x y z t : V}
  {a b c : List I} {k : ℕ}

theorem splice (free : BridgeFree (Before rows) k)
    (left : Route rows x y a) (right : Route rows z t b)
    (link : Route rows t x c) (ha : a.Nodup) (hb : b.Nodup) (hc : c.Nodup)
    (off : List.Disjoint (a ++ b) c) (budget : a.length + b.length + c.length ≤ k)
    (hit : ¬ List.Disjoint a b) :
    ∃ w, Route rows x t w ∧ w.Nodup ∧ w.length < a.length + b.length ∧ w ⊆ a ++ b := by
  obtain ⟨l,i,r,u,v,rfl,rfl,first⟩ := (contact a b).resolve_left hit
  obtain ⟨s,_,start,on,_⟩ := parts left
  obtain ⟨_,d,_,out,finish⟩ := parts right
  simp only [clean,List.nodup_cons,List.disjoint_cons_right,List.disjoint_append_right,
    List.disjoint_append_left,List.disjoint_cons_left] at ha hb off first
  simp only [List.length_append,List.length_cons] at budget
  have dis : (v ++ c ++ l).Nodup := by
    simp only [clean,List.disjoint_append_left]
    exact ⟨⟨hb.2.1.2,hc,off.2.2.2⟩,ha.1,List.disjoint_comm.mp first.2.2,
      List.disjoint_comm.mp off.1.1⟩
  have absent : i ∉ v ++ c ++ l := by
    simp only [List.mem_append,not_or]
    exact ⟨⟨hb.2.1.1,off.2.2.1⟩,ha.2.2.1⟩
  have subs : l ++ v ⊆ (l ++ i :: r) ++ (u ++ i :: v) := by
    intro j h
    simp only [List.mem_append,List.mem_cons] at h ⊢
    tauto
  by_cases same : s = d
  · subst d
    exact ⟨_,start.append finish,clean.mpr ⟨ha.1,hb.2.1.2,first.2.2⟩,
      by simp only [List.length_append,List.length_cons]; omega,subs⟩
  rcases listBefore_total (paths := rows) on.1 out.2.1 same with f|g
  · refine ⟨_,start.append (.cons f finish),clean.mpr ⟨ha.1,
      List.nodup_cons.mpr hb.2.1,List.disjoint_cons_right.mpr first.2⟩,?_,?_⟩
    · simp only [List.length_append,List.length_cons]; omega
    intro j h
    simp only [List.mem_append,List.mem_cons] at h ⊢
    tauto
  exact ((finish.append link).append start).forbidden dis absent g
    (by simp only [List.length_append]; omega) free |>.elim

end OnlineReachabilityPreservers.Fold
