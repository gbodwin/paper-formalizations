import OnlineReachabilityPreservers.SpanRectangle

/-! Gaps of at most g+7 steps between different blocks also descend. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)
include h

theorem down_seven {a b : ℕ} {P : Fin p} (ab : a ≤ b) (bl : b ≤ w.l)
    (x : w.v a ∈ rows P) (y : w.v b ∈ rows P)
    (ne : block rows W P (w.v a) ≠ block rows W P (w.v b))
    (off : ∀ j, a ≤ j → j < b → w.r j ≠ P) :
    g+3 ≤ b-a ∧ (b-a ≤ g+7 → g+3 ≤ b-a ∧ block rows W P (w.v b) < block rows W P (w.v a)) := by
  have short := w.down h ab bl x y ne off
  by_cases e : b-a ≤ g+6
  · have back := short.2 e
    have dist : g+3 ≤ b-a := by
      by_contra! small
      have close : SourceAudit.BeforeIn rows P (w.v b) (w.v a) :=
        ⟨y,x,lt_of_not_ge fun le => back.not_ge (Nat.div_le_div_right le)⟩
      refine h.cycle close (w.segment ab bl) ?_ ?_ ?_
      · apply List.nodup_ofFn.mpr
        intro i j eq
        apply Fin.ext
        rcases lt_trichotomy i.val j.val with ij|same|ji
        · have := w.spacing h (by omega) (by omega) eq
          omega
        · exact same
        have := w.spacing h (by omega) (by omega) eq.symm
        omega
      · intro m
        obtain ⟨j,eq⟩ := List.mem_ofFn.mp m
        exact off _ (by omega) (by omega) eq
      rw [List.length_ofFn]
      omega
    exact ⟨dist,fun _ => ⟨dist,back⟩⟩
  refine ⟨by omega,fun le => ⟨by omega,?_⟩⟩
  have eq : b = a+g+7 := by omega
  subst b
  apply lt_of_not_ge
  intro bad
  have lt := lt_of_le_of_ne bad ne
  exact w.no_seven h bl off ⟨x,y,lt_of_not_ge fun z => lt.not_ge (Nat.div_le_div_right z)⟩

/-- No step close to either endpoint can be on the river parent. -/
theorem edge {i : ℕ} (il : i < w.l) (close : i ≤ g+2 ∨ w.l-(i+1) ≤ g+2) :
    w.r i ≠ w.R := by
  intro hit
  have x := w.step i il
  have same := w.same i il
  rw [hit] at x same
  rcases close with first|last
  · have near := w.down_seven h (Nat.zero_le i) il.le w.river.1 x.1 (w.diff i il hit).symm
      (fun j _ ji e => by have := w.spacing h ji il (e.trans hit.symm); omega)
    omega
  have far := w.down_seven h il le_rfl x.2.1 w.river.2.1 (by rw [← same,← w.ends]; exact w.diff i il hit)
    (fun j ij jl e => by have := w.spacing h ij jl (hit.trans e.symm); omega)
  omega

end OnlineReachabilityPreservers.Span.Trace
