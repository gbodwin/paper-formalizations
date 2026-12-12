import OnlineReachabilityPreservers.GladeExample

/-! A triangle cannot be covered by a rooted forest on the same vertices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Glade.Example
open Grove

private theorem triangle {h : ℕ} (pos : 0 < h) : ¬ Forest rows h := by
  have steps : ∀ x y : Fin 3, x < y →
      SourceAudit.BeforeIn rows 0 x y ∧ SourceAudit.BeforeIn rows 1 y x := by
    unfold SourceAudit.BeforeIn
    decide +kernel
  have edge : ∀ x y : Fin 3, x < y → Back rows h 0 x y := by
    intro x y lt
    exact ⟨(steps x y lt).1,[1],.single (steps x y lt).2,by simp,by decide,pos⟩
  rintro ⟨E,r,inc,one,cover⟩
  have force : ∀ x y : Fin 3, x < y → r 0 x ≤ r 0 y → E 0 x y := by
    intro x y lt le
    exact (cover 0 _ _ (edge x y lt)).resolve_right fun e => (not_lt_of_ge le) (inc _ _ _ e)
  have rev : ∀ x y : Fin 3, x < y → r 0 y ≤ r 0 x → E 0 y x := by
    intro x y lt le
    exact (cover 0 _ _ (edge x y lt)).resolve_left fun e => (not_lt_of_ge le) (inc _ _ _ e)
  rcases le_total (r 0 0) (r 0 1) with a|a
  · rcases le_total (r 0 1) (r 0 2) with b|b
    · exact (by decide : (0 : Fin 3) ≠ 1) (one 0 _ _ _ (force 0 2 (by decide) (a.trans b)) (force 1 2 (by decide) b))
    exact (by decide : (0 : Fin 3) ≠ 2) (one 0 _ _ _ (force 0 1 (by decide) a) (rev 1 2 (by decide) b))
  rcases le_total (r 0 0) (r 0 2) with b|b
  · exact (by decide : (0 : Fin 3) ≠ 1) (one 0 _ _ _ (force 0 2 (by decide) b) (force 1 2 (by decide) (a.trans b)))
  exact (by decide : (1 : Fin 3) ≠ 2) (one 0 _ _ _ (rev 0 1 (by decide) a) (rev 0 2 (by decide) b))

theorem strict {h : ℕ} (pos : 0 < h) : Budget rows h ∧ ¬ Near rows h := by
  refine ⟨allowed h,?_⟩
  rintro ⟨mid,sub,mass,forest⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at mass
  have a := (sub 0).length_le
  have b := (sub 1).length_le
  have l : (rows 0).length = 3 := rfl
  have r : (rows 1).length = 3 := rfl
  have eq : mid = rows := by
    funext i
    fin_cases i
    · exact (sub 0).eq_of_length_le (by omega)
    exact (sub 1).eq_of_length_le (by omega)
  exact triangle pos (eq ▸ forest)

end OnlineReachabilityPreservers.Detour.Glade.Example
