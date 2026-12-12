import OnlineReachabilityPreservers.SpanRectangle

/-! Seven-step gaps between different blocks also descend. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
variable {n p W k : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k T) (h : Clean rows k)
include h

theorem down_seven {a b : ℕ} {P : Fin p} (ab : a ≤ b) (bl : b ≤ w.l)
    (x : w.v a ∈ rows P) (y : w.v b ∈ rows P)
    (ne : block rows W P (w.v a) ≠ block rows W P (w.v b))
    (off : ∀ j, a ≤ j → j < b → w.r j ≠ P) :
    3 ≤ b-a ∧ (b-a ≤ 7 → 3 ≤ b-a ∧ block rows W P (w.v b) < block rows W P (w.v a)) := by
  have short := w.down h ab bl x y ne off
  by_cases e : b-a ≤ 6
  · exact ⟨(short.2 e).1,fun _ => short.2 e⟩
  refine ⟨by omega,fun le => ⟨by omega,?_⟩⟩
  have eq : b = a+7 := by omega
  subst b
  apply lt_of_not_ge
  intro bad
  have lt := lt_of_le_of_ne bad ne
  exact w.no_seven h bl off ⟨x,y,lt_of_not_ge fun g => lt.not_ge (Nat.div_le_div_right g)⟩

end OnlineReachabilityPreservers.Span.Trace
