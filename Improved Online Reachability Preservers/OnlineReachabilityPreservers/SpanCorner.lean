import OnlineReachabilityPreservers.SpanTrace

/-! A repeated path leaving at most one exterior step violates unique
intersection or gives a three-bridge, in either orientation. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k g : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k g T) (h : Clean rows k g)

theorem endpoint {i : ℕ} (il : i < w.l) (endpt : i = 0 ∨ i+1 = w.l) : w.r i ≠ w.R := by
  intro e
  apply w.diff i il e
  rcases endpt with rfl|last
  · rfl
  have same := w.same i il
  rw [e,last] at same
  exact same.trans w.ends.symm

theorem neighbors {i : ℕ} (il : i+1 < w.l) : w.r i ≠ w.r (i+1) := by
  intro eq
  exact w.apart i _ (by omega) il eq (w.same i (by omega))

include h in
theorem narrow {a b : ℕ} (ab : a < b) (bl : b < w.l) (eq : w.r a = w.r b) :
    b-(a+1) ≤ 2*g+7 := by
  have l := w.small.trans h.high
  by_contra! wide
  have x := (w.step a (by omega)).1
  have y := (w.step b bl).2.1
  have same := w.same b bl
  rw [← eq] at y same
  have ne : w.v a ≠ w.v (b+1) := by
    intro e
    apply w.apart _ _ ab bl eq
    rw [e,same]
  have three : 3 ≤ k := by have := h.low; omega
  by_cases left : a = 0
  · subst a
    have pr := w.endpoint (by omega : 0 < w.l) (.inl rfl)
    by_cases right : b+1 = w.l
    · rw [right] at y
      exact listBefore_ne w.river (h.unique pr x w.river.1 y w.river.2.1)
    have last : b+1+1 = w.l := by omega
    have z := w.step (b+1) (by omega)
    rw [last] at z
    have cr := w.endpoint (by omega : b+1 < w.l) (.inr last)
    have pc := eq.trans_ne (w.neighbors (by omega : b+1 < w.l))
    rcases listBefore_total (paths := rows) x y ne with xy|yx
    · exact (h.free three).false (threeListBridge pc pr.symm cr.symm xy z w.river)
    exact (h.free three).false (threeListBridge pr pc.symm cr yx w.river z)
  have first : a = 1 := by omega
  have last : b+1 = w.l := by omega
  have pr := eq.trans_ne (w.endpoint bl (.inr last))
  subst a
  rw [last] at y ne
  have z := w.step 0 (by omega)
  have cr := w.endpoint (by omega : 0 < w.l) (.inl rfl)
  have cp := w.neighbors (by omega : 0+1 < w.l)
  rcases listBefore_total (paths := rows) x y ne with xy|yx
  · exact (h.free three).false (threeListBridge cp cr.symm pr.symm z xy w.river)
  exact (h.free three).false (threeListBridge pr.symm cr cp w.river yx z)

end OnlineReachabilityPreservers.Span.Trace
