import OnlineReachabilityPreservers.CrownHalf

/-! A reverse route may use the joining row at its last step.
Merge adjacent steps before applying the bridge exclusion. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {i j : I}
  {x y w v : V} {l : List I} {G : I → V → Prop}

theorem trans (left : Before rows i w x) (right : Before rows i x y) :
    Before rows i w y := ⟨left.1,right.2.1,lt_trans left.2.2 right.2.2⟩

theorem guard (r : Route rows w x l) (ok : ∀ s ∈ l, ∀ u, G s u) :
    Guarded rows G w x l := by
  induction r with
  | nil => exact .nil _
  | cons step _ ih =>
    exact .cons ⟨step,ok _ (by simp) _⟩ (ih (fun s m => ok s (by simp [m])))

theorem last_off (r : Route rows w x l) (miss : j ∉ l.dropLast) (off : x ∉ rows j) :
    j ∉ l := by
  induction r with
  | nil => simp
  | @cons s w t x l step rest ih =>
    cases l with
    | nil =>
      cases rest
      simpa using (show j ≠ s from fun eq => off (eq ▸ step.2.1))
    | cons a l =>
      simp only [List.dropLast_cons_cons,List.mem_cons,not_or] at miss
      exact fun m => ih miss.2 off ((List.mem_cons.mp m).resolve_left miss.1)

theorem join (r : Guarded rows G w x l) (nd : l.Nodup) (miss : i ∉ l.dropLast)
    (step : Before rows i x y) (ok : G i y) :
    ∃ a, Guarded rows G w y a ∧ a.Nodup ∧ a.Sublist (l ++ [i]) := by
  induction r with
  | nil => exact ⟨[i],.cons ⟨step,ok⟩ (.nil _),by simp,.refl _⟩
  | @cons s w t x l edge rest ih =>
    cases l with
    | nil =>
      cases rest
      by_cases e : s = i
      · subst s
        exact ⟨[i],.cons ⟨trans edge.1 step,ok⟩ (.nil _),by simp,(List.Sublist.refl _).cons _⟩
      exact ⟨[s,i],.cons edge (.cons ⟨step,ok⟩ (.nil _)),by simp [e],.refl _⟩
    | cons a l =>
      simp only [List.dropLast_cons_cons,List.mem_cons,not_or] at miss
      obtain ⟨k,path,simple,sub⟩ := ih (List.nodup_cons.mp nd).2 miss.2 step
      have out : s ∉ k := fun m => by
        have sh := sub.subset m
        simp only [List.mem_append,List.mem_singleton] at sh
        exact (List.nodup_cons.mp nd).1 (sh.resolve_right (Ne.symm miss.1))
      exact ⟨s::k,.cons edge path,List.nodup_cons.mpr ⟨out,simple⟩,sub.cons_cons s⟩

theorem end_cases (l : List I) {r : I} (m : r ∉ l.tail.dropLast) :
    r ∉ l.dropLast ∨ ∃ a, l = r :: a := by
  cases l with
  | nil => simp
  | cons s l =>
    by_cases eq : s = r
    · exact .inr ⟨_,by rw [eq]⟩
    left
    cases l with
    | nil => simp
    | cons => simpa [List.dropLast_cons_cons,Ne.symm eq] using m

end OnlineReachabilityPreservers.Detour.Interior
