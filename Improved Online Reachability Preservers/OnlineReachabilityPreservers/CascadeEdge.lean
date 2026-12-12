import OnlineReachabilityPreservers.CascadeGap

/-! A competing segment off an original path cannot have a repeated
label covering all but at most one of its steps. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade.Quiet
open Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k W : ℕ} {rows : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)}
variable (h : Quiet rows W k r T) (w : Trace rows W k (r+1) T)
include h

theorem margin {a b i j : ℕ} {P : Fin p} (bl : b ≤ w.l)
    (cmp : Before rows P (w.v a) (w.v b))
    (off : ∀ q, a ≤ q → q < b → w.r q ≠ P)
    (ai : a ≤ i) (ij : i < j) (jb : j < b) (eq : w.r i = w.r j) :
    2 ≤ i-a + (b-(j+1)) := by
  by_contra! few
  have x := (w.step i (by omega)).1
  have y := (w.step j (by omega)).2.1
  have same := w.same j (by omega)
  rw [← eq] at y same
  have ne : w.v i ≠ w.v (j+1) := by
    intro e
    apply w.apart _ _ ij (by omega) eq
    rw [e,same]
  have pr := off i ai (by omega)
  by_cases left : a = i
  · subst i
    by_cases last : j+1 = b
    · rw [last] at y
      exact listBefore_ne cmp (h.one pr x cmp.1 y cmp.2.1)
    have last : j+1+1 = b := by omega
    have z := w.step (j+1) (by omega)
    rw [last] at z
    have pc := eq.trans_ne (w.neighbors (by omega : j+1 < w.l))
    have cr := off (j+1) (by omega) (by omega)
    rcases listBefore_total (paths := rows) x y ne with xy|yx
    · exact h.toBase.miss pc xy z pr.symm cr.symm cmp.1 cmp.2.1
    exact h.toBase.miss pr yx cmp pc.symm cr z.1 z.2.1
  have first : i = a+1 := by omega
  have last : j+1 = b := by omega
  subst i
  rw [last] at y ne
  have z := w.step a (by omega)
  have cr := off a le_rfl (by omega)
  have cp := w.neighbors (by omega : a+1 < w.l)
  rcases listBefore_total (paths := rows) x y ne with xy|yx
  · exact h.toBase.miss cp z xy cr.symm pr.symm cmp.1 cmp.2.1
  exact h.toBase.miss pr.symm cmp yx cr cp z.1 z.2.1

theorem distance {a b : ℕ} {P : Fin p} (ab : a ≤ b) (bl : b ≤ w.l)
    (on : w.v a ∈ rows P) (start : w.v a ∈ T P) (stop : w.v b ∈ rows P)
    (ne : block rows W P (w.v a) ≠ block rows W P (w.v b))
    (off : ∀ i, a ≤ i → i < b → w.r i ≠ P) :
    r+4 ≤ b-a ∧ (b-a ≤ r+7 → block rows W P (w.v b) < block rows W P (w.v a)) := by
  constructor
  · by_contra! near
    exact near.not_ge (h.gap w ab bl on start stop ne off (h.short w bl (by omega))).1
  intro short
  apply lt_of_not_ge
  intro bad
  have cmp : Before rows P (w.v a) (w.v b) :=
    ⟨on,stop,lt_of_not_ge fun ge => (lt_of_le_of_ne bad ne).not_ge (Nat.div_le_div_right ge)⟩
  have distinct {i j} (ai : a ≤ i) (ij : i < j) (jb : j < b) (eq : w.r i = w.r j) : False := by
    have := h.spacing w ij (by omega) eq
    have := h.margin w bl cmp off ai ij jb eq
    omega
  refine bad.not_gt (h.gap w ab bl on start stop ne off ?_).2
  apply List.nodup_ofFn.mpr
  intro i j e
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with ij|same|ji
  · exact (distinct (by omega) (by omega) (by omega) e).elim
  · exact same
  exact (distinct (by omega) (by omega) (by omega) e.symm).elim

end OnlineReachabilityPreservers.Cascade.Quiet
