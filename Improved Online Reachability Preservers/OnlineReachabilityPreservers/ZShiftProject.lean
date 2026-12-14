import OnlineReachabilityPreservers.ZShiftPoints

/-! Project a gap in a copied row to the original row. Only the
projection of this particular row needs to be simple. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
variable {V U : Type} [LinearOrder V] [LinearOrder U] {l : List V} {a b : List U}
  {x y : U} {f : V → U}

theorem projected_index (nd : (l.map f).Nodup) {z : V} (on : z ∈ l) :
    (l.map f).idxOf (f z) = l.idxOf z := by
  induction l with
  | nil => simp at on
  | cons v tail ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp on with h|m
    · subst z; simp
    have ne : f v ≠ f z := fun e => nd.1 (e.symm ▸ List.mem_map_of_mem m)
    rw [List.map_cons,List.idxOf_cons_ne _ ne,List.idxOf_cons_ne _ (ne ∘ congrArg f),ih nd.2 m]

theorem index_sublist (part : a.Sublist b) (nd : b.Nodup) (mx : x ∈ a) :
    a.idxOf x ≤ b.idxOf x := by
  induction part with
  | slnil => simp at mx
  | @cons u v z sub ih =>
    obtain ⟨no,s⟩ := List.nodup_cons.mp nd
    have nx : z ≠ x := fun e => no (e.symm ▸ sub.subset mx)
    rw [List.idxOf_cons_ne _ nx]
    exact (ih s mx).trans (Nat.le_succ _)
  | @cons_cons u v z sub ih =>
    by_cases hx : z = x
    · subst z; simp
    rw [List.idxOf_cons_ne _ hx,List.idxOf_cons_ne _ hx]
    exact Nat.succ_le_succ (ih (List.nodup_cons.mp nd).2
      ((List.mem_cons.mp mx).resolve_left (Ne.symm hx)))

theorem gap_sublist (part : a.Sublist b) (nd : b.Nodup) (mx : x ∈ a) (my : y ∈ a)
    {h : ℕ} (lt : a.idxOf x + h < a.idxOf y) : b.idxOf x + h < b.idxOf y := by
  induction part with
  | slnil => simp at mx
  | @cons u v z sub ih =>
    obtain ⟨no,s⟩ := List.nodup_cons.mp nd
    have d := ih s mx my lt
    have nx : z ≠ x := fun e => no (e.symm ▸ sub.subset mx)
    have ny : z ≠ y := fun e => no (e.symm ▸ sub.subset my)
    rw [List.idxOf_cons_ne _ nx,List.idxOf_cons_ne _ ny]
    omega
  | @cons_cons u v z sub ih =>
    obtain ⟨no,s⟩ := List.nodup_cons.mp nd
    have ny : z ≠ y := by rintro rfl; simp at lt
    rw [List.idxOf_cons_ne _ ny] at lt ⊢
    have m := (List.mem_cons.mp my).resolve_left (Ne.symm ny)
    by_cases hx : z = x
    · subst z
      simp only [List.idxOf_cons_self] at lt ⊢
      have inc := index_sublist sub s m
      omega
    rw [List.idxOf_cons_ne _ hx] at lt ⊢
    have d := ih s ((List.mem_cons.mp mx).resolve_left (Ne.symm hx)) m (by omega)
    omega

end OnlineReachabilityPreservers.ShiftWidth
