import OnlineReachabilityPreservers.DetourRoute

/-! Two directed routes on disjoint sets of rows can be joined by a
single comparison on the repeated parent. This also handles a meeting
at a vertex, in which case the comparison is omitted. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {paths : I → List V}
  {P R : I} {a b u z s t : V} {A B C D : List I} {k : ℕ}

/-- The order needed to join two reserves on the parent. -/
theorem Route.join_on_row (left : Route paths u s C) (right : Route paths t z D)
    (hs : s ∈ paths P) (ht : t ∈ paths P)
    (le : (paths P).idxOf s ≤ (paths P).idxOf t) :
    ∃ E, Route paths u z E ∧ E.Sublist (C ++ P :: D) := by
  rcases le.eq_or_lt with eq | lt
  · have same : s = t := (List.idxOf_inj hs).mp eq
    subst t
    exact ⟨_,left.append right, (List.Sublist.cons P (List.Sublist.refl D)).append_left C⟩
  exact ⟨_,left.append (.cons ⟨hs,ht,lt⟩ right), List.Sublist.refl _⟩

/-- If the exterior and the two reserves fit the cutoff, the right
reserve must start strictly before the left reserve lands. -/
theorem reserve_order (free : BridgeFree (Before paths) k)
    (river : Before paths R a b) (first : Route paths a u A) (last : Route paths z b B)
    (left : Route paths u s C) (right : Route paths t z D)
    (hs : s ∈ paths P) (ht : t ∈ paths P)
    (distinct : (R :: (A ++ (C ++ P :: D) ++ B)).Nodup)
    (budget : A.length + B.length + C.length + D.length + 2 ≤ k) :
    Before paths P t s := by
  refine ⟨ht,hs,lt_of_not_ge ?_⟩
  intro le
  obtain ⟨E,route,sub⟩ := left.join_on_row right hs ht le
  have keep : (A ++ E ++ B).Sublist (A ++ (C ++ P :: D) ++ B) :=
    (sub.append_left _).append_right _
  obtain ⟨off,nd⟩ := List.nodup_cons.mp distinct
  apply ((first.append route).append last).forbidden (keep.nodup nd)
    (fun m => off (keep.subset m)) river _ free
  have bound := keep.length_le
  simp only [List.length_append,List.length_cons] at bound ⊢
  omega

end OnlineReachabilityPreservers.Detour
