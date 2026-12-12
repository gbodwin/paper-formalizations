import OnlineReachabilityPreservers.ReturnCorridorCut

/-! The two restrictions put the reserve rows into disjoint layers.
An exterior label can belong to neither layer. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Corridor
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {A B C D : List I}

private theorem insert (base : (A ++ B).Nodup) (unique : C.Nodup)
    (fresh : ∀ j ∈ C, j ∉ A ++ B) : (A ++ C ++ B).Nodup := by
  obtain ⟨na,nb,apart⟩ := List.nodup_append.mp base
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨na,unique,?_⟩,nb,?_⟩
  · rintro a ha c hc rfl
    exact fresh _ hc (List.mem_append.mpr (.inl ha))
  rintro a ha b hb rfl
  rcases List.mem_append.mp ha with m|m
  · exact apart _ m _ hb rfl
  exact fresh _ m (List.mem_append.mpr (.inr hb))

theorem labels {R P : I} {mid kept : I → List V} {a b u z t : V}
    (sub : ∀ i, (kept i).Sublist (mid i)) (river : Before kept R a b)
    (first : Route kept a u A) (last : Route kept z b B) (live : t ∈ kept P)
    (base : (R :: (A ++ P :: B)).Nodup)
    (cn : C.Nodup) (inactive : ∀ j ∈ C, mid j = [])
    (dn : D.Nodup) (inside : ∀ j ∈ D, mid j ≠ []) (gone : ∀ j ∈ D, kept j = []) :
    (R :: (A ++ (C ++ P :: D) ++ B)).Nodup := by
  have active (j) (m : j ∈ R :: (A ++ P :: B)) : ∃ x, x ∈ kept j := by
    rcases List.mem_cons.mp m with eq|m
    · subst j; exact ⟨_,river.1⟩
    rcases List.mem_append.mp m with m|m
    · exact first.active m
    rcases List.mem_cons.mp m with eq|m
    · subst j; exact ⟨_,live⟩
    exact last.active m
  have d : ((R :: (A ++ [P])) ++ D ++ B).Nodup := by
    apply insert (by simpa using base) dn
    intro j hj m
    obtain ⟨x,hx⟩ := active j (by simpa using m)
    simp [gone j hj] at hx
  have c : ((R :: A) ++ C ++ (P :: (D ++ B))).Nodup := by
    apply insert (by simpa using d) cn
    intro j hj m
    have miss : j ∉ D := fun hit => inside j hit (inactive j hj)
    have orig : j ∈ R :: (A ++ P :: B) := by
      simpa only [List.mem_cons,List.mem_append,miss,false_or,or_assoc] using m
    obtain ⟨x,hx⟩ := active j orig
    have hit := (sub j).subset hx
    simp [inactive j hj] at hit
  simpa using c

end OnlineReachabilityPreservers.Detour.Corridor
