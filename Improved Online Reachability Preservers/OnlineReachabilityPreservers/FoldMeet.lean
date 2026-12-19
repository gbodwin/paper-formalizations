import OnlineReachabilityPreservers.FoldReturn

/-! The three-step uniqueness argument of CascadeMeet with one common
set of auxiliary paths. Only the different-last-path case needs a pair
of consecutive reversals. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fold
open Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k : ℕ} {rows kept : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)} {i j a b c d : Fin p} {x y z t u v : Fin n}

/-- The cycles need only be absent among the selected incidences.
Returns are always measured in the original system. -/
structure Context (rows kept : Fin p → List (Fin n)) (k : ℕ) : Prop
    extends Cascade.Base kept k where
  full : BridgeFree (Before rows) k
  lift : ∀ ⦃i u v⦄, Before kept i u v → Before rows i u v

structure View (rows kept : Fin p → List (Fin n)) (T : Fin p → Finset (Fin n))
    (r : ℕ) (i : Fin p) (x y : Fin n) : Prop where
  step : Before kept i x y
  turn : Turn rows T r i x y

structure Chain (rows kept : Fin p → List (Fin n)) (T : Fin p → Finset (Fin n))
    (r : ℕ) (i j a : Fin p) (x y z t : Fin n) : Prop where
  ij : i ≠ j
  ja : j ≠ a
  l : View rows kept T r i x y
  m : View rows kept T r j y z
  e : View rows kept T r a z t

namespace Chain
variable (h : Context rows kept k) (budget : 2*r+6 ≤ k)
  (s : Chain rows kept T r i j a x y z t) (w : Chain rows kept T r b c d x u v t)
include h s

theorem apart : i ≠ a := by
  intro eq
  have zi := s.e.step.1
  rw [← eq] at zi
  exact listBefore_ne s.m.step (h.one s.ij s.l.step.2.1 s.m.step.1 zi s.m.step.2.1)

theorem absent : x ∉ kept a := by
  intro hit
  exact h.miss s.ij s.l.step s.m.step (s.apart h).symm s.ja.symm hit s.e.step.1

include w
theorem outside : i ≠ c ∧ i ≠ d ∧ j ≠ d := by
  refine ⟨?_,?_,?_⟩
  · intro e
    have on := s.l.step.1
    rw [e] at on
    exact listBefore_ne w.l.step (h.one w.ij w.l.step.1 on w.l.step.2.1 w.m.step.1)
  · intro e
    exact w.absent h (e ▸ s.l.step.1)
  intro e
  have on := w.e.step.2.1
  rw [← e] at on
  exact listBefore_ne s.e.step (h.one s.ja s.m.step.2.1 s.e.step.1 on s.e.step.2.1)

include budget
theorem sameLast (last : a = d) (different : j ≠ c)
    (order : z = v ∨ Before kept a z v) : False := by
  subst d
  obtain ⟨ic,ia,ja⟩ := s.outside h w
  obtain ⟨bj,ba,ca⟩ := w.outside h s
  have ij := s.ij
  have bc := w.ij
  have suffix : ∃ e : List ℕ, Trip rows T T z v e 1 ∧ (e = [] ∨ e = [a.val+2]) := by
    rcases order with rfl|zv
    · exact ⟨[],fun _ => ⟨[],.nil _,by simp,by simp,by simp⟩,.inl rfl⟩
    exact ⟨_,.single s.e.turn.live (h.lift zv),.inr rfl⟩
  obtain ⟨e,last,opt⟩ := suffix
  by_cases ib : i = b
  · subst b
    have back := w.l.turn.flip (u := y) (.inr s.l.turn.step)
    refine ((back.join s.m.turn.go).join last).clash h.full w.m.turn.live w.m.turn.step (by omega) ?_
    rcases opt with rfl|rfl <;> simp <;> omega
  have back := w.l.turn.flip (u := x) (.inl rfl)
  refine (((back.join s.l.turn.go).join s.m.turn.go).join last).clash h.full w.m.turn.live w.m.turn.step (by omega) ?_
  rcases opt with rfl|rfl <;> simp <;> omega

theorem otherLast (ad : a ≠ d) (jc : j ≠ c) : False := by
  obtain ⟨ic,id,jd⟩ := s.outside h w
  obtain ⟨bj,ba,ca⟩ := w.outside h s
  have ij := s.ij
  have ja := s.ja
  have ia := s.apart h
  have bc := w.ij
  have cd := w.ja
  have bd := w.apart h
  by_cases ib : i = b
  · subst b
    have back := w.l.turn.pair w.m.turn bc h.full (by omega) (u := y) (.inr s.l.turn.step)
    refine ((back.join s.m.turn.go).join s.e.turn.go).clash h.full w.e.turn.live w.e.turn.step (by omega) ?_
    simp; omega
  have back := w.l.turn.pair w.m.turn bc h.full (by omega) (u := x) (.inl rfl)
  refine (((back.join s.l.turn.go).join s.m.turn.go).join s.e.turn.go).clash
    h.full w.e.turn.live w.e.turn.step (by omega) ?_
  simp; omega

theorem unique : i = b ∧ y = u ∧ j = c ∧ z = v ∧ a = d := by
  have middle : j = c := by
    by_contra jc
    by_cases ad : a = d
    · subst d
      by_cases zv : z = v
      · exact s.sameLast h budget w rfl jc (.inl zv)
      rcases listBefore_total (paths := kept) s.e.step.1 w.e.step.1 zv with e|e
      · exact s.sameLast h budget w rfl jc (.inr e)
      exact w.sameLast h budget s rfl (Ne.symm jc) (.inr e)
    exact s.otherLast h budget w ad jc
  subst c
  have yu := h.fork s.ij w.ij s.l.step w.l.step s.m.step.1 w.m.step.1
  subst u
  have ib : i = b := by
    by_contra ne
    exact listBefore_ne s.l.step (h.one ne s.l.step.1 w.l.step.1 s.l.step.2.1 w.l.step.2.1)
  have zv : z = v := by
    by_contra ne
    have ad : a ≠ d := by
      rintro rfl
      exact ne (h.one s.ja s.m.step.2.1 s.e.step.1 w.m.step.2.1 w.e.step.1)
    rcases listBefore_total (paths := kept) s.m.step.2.1 w.m.step.2.1 ne with e|e
    · exact h.miss w.ja e w.e.step s.ja.symm ad s.e.step.1 s.e.step.2.1
    exact h.miss s.ja e s.e.step w.ja.symm ad.symm w.e.step.1 w.e.step.2.1
  subst v
  refine ⟨ib,rfl,rfl,rfl,?_⟩
  by_contra ne
  exact listBefore_ne s.e.step (h.one ne s.e.step.1 w.e.step.1 s.e.step.2.1 w.e.step.2.1)

end Chain
end OnlineReachabilityPreservers.Fold
