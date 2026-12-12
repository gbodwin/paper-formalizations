import OnlineReachabilityPreservers.SpanCorner

/-! The spacing of repeated steps does not require the full descent argument. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Span.Trace
open Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p W k : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
variable (w : Trace rows W k T) (h : Clean rows k)
include h

theorem spacing {a b : ℕ} (ab : a < b) (bl : b < w.l) (eq : w.r a = w.r b) : a+4 ≤ b := by
  by_contra! lt
  have last := (w.step b bl).1
  rw [← eq] at last
  have ne := w.apart a b ab bl eq
  rw [w.same a (by omega)] at ne
  have away (j : ℕ) (aj : a+1 ≤ j) (jb : j < b) : w.r j ≠ w.r a := by
    intro e
    by_cases first : j = a+1
    · subst j
      exact w.neighbors (by omega) e.symm
    have endEq : b = j+1 := by omega
    subst b
    exact w.neighbors bl (e.trans eq)
  have := (w.down h ab bl.le (w.step a (by omega)).2.1 last ne away).2 (by omega)
  omega

theorem trigger {a : ℕ} (al : a+4 < w.l) (eq : w.r a = w.r (a+4)) :
    Before rows (w.r a) (w.v (a+5)) (w.v a) ∧
      ∃ P x, x ∈ T P ∧ Cross rows W P x 3 := by
  have last := w.step (a+4) al
  have same := w.same (a+4) al
  rw [← eq] at last same
  have ne := w.apart a (a+4) (by omega) al eq
  rw [w.same a (by omega)] at ne
  have away (j : ℕ) (aj : a+1 ≤ j) (jb : j < a+4) : w.r j ≠ w.r a := by
    intro e
    have := w.spacing h aj (by omega) e.symm
    omega
  have lt := ((w.down h (by omega : a+1 ≤ a+4) al.le (w.step a (by omega)).2.1 last.1
    ne away).2 (by omega)).2
  constructor
  · rw [same,← w.same a (by omega)] at lt
    exact ⟨last.2.1,(w.step a (by omega)).1,lt_of_not_ge fun le => lt.not_ge (Nat.div_le_div_right le)⟩
  refine ⟨_,_,w.hit a (by omega),_,_,w.segment (by omega : a+1 ≤ a+4) al.le,?_,?_,?_,last.1,lt⟩
  · apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with ij|same|ji
    · have := w.spacing h (by omega) (by omega) e
      omega
    · exact same
    have := w.spacing h (by omega) (by omega) e.symm
    omega
  · intro m
    obtain ⟨j,e⟩ := List.mem_ofFn.mp m
    exact away _ (by omega) (by omega) e
  rw [List.length_ofFn]
  omega

end OnlineReachabilityPreservers.Span.Trace
