import OnlineReachabilityPreservers.TangleWalk

/-! Repeated vertices can be removed before testing a return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
variable {V I : Type*} [DecidableEq V]
  {rows : I → List V} {b a x : V} {es : List (Step I V)}

theorem suffix (w : Walk rows b a es) (simple : Forest es) (atX : ¬ Avoids x es) :
    ∃ p, Walk rows x a p ∧ Forest p ∧ p.Sublist es := by
  induction w with
  | nil => exact (atX (by simp [Avoids])).elim
  | @cons u v z i es uv tail ih =>
    by_cases h : x = u
    · subst x
      exact ⟨_,.cons uv tail,simple,List.Sublist.refl _⟩
    rw [Forest] at simple
    by_cases g : x = v
    · subst x
      exact ⟨_,tail,simple.2.2,List.sublist_cons_of_sublist _ (.refl _)⟩
    have later : ¬ Avoids x es := by
      intro miss
      apply atX
      intro e me
      rcases List.mem_cons.mp me with rfl|m
      · exact ⟨h,g⟩
      exact miss e m
    obtain ⟨p,w,s,sub⟩ := ih simple.2.2 later
    exact ⟨p,w,s,List.sublist_cons_of_sublist _ sub⟩

theorem shorten (w : Walk rows b a es) :
    ∃ p, Walk rows b a p ∧ Forest p ∧ p.Sublist es := by
  induction w with
  | nil => exact ⟨[],.nil _,by simp [Forest]⟩
  | @cons u v z i es uv tail ih =>
    obtain ⟨p,w,s,sub⟩ := ih
    by_cases h : u = v
    · subst v
      exact ⟨p,w,s,List.sublist_cons_of_sublist _ sub⟩
    by_cases g : Avoids u p
    · exact ⟨_,.cons uv w,show Forest ((i,u,v)::p) from ⟨h,g,s⟩,sub.cons_cons _⟩
    obtain ⟨p',w',s',sub'⟩ := suffix w s g
    exact ⟨p',w',s',List.sublist_cons_of_sublist _ (sub'.trans sub)⟩

end OnlineReachabilityPreservers.Tangle
