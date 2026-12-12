import OnlineReachabilityPreservers.CascadeLeg
import OnlineReachabilityPreservers.SpanSplit

/-! If short active crossings are absent, every repeat in a projected
bridge has a long gap. No condition is needed on cycles within blocks. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Detour OnlineReachabilityPreservers.Span Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r k W : ℕ} {rows : Fin p → List (Fin n)}
  {T : Fin p → Finset (Fin n)}

structure Quiet (rows : Fin p → List (Fin n)) (W k r : ℕ) (T : Fin p → Finset (Fin n))
    : Prop extends Base rows k where
  high : k ≤ 2*r+13
  silent : ¬ ∃ P x, x ∈ T P ∧ ActiveCross rows W T P x (r+3)

namespace Quiet
variable (h : Quiet rows W k r T) (w : Trace rows W k (r+1) T)
include h

theorem gap {a b : ℕ} {P : Fin p} (ab : a ≤ b) (bl : b ≤ w.l)
    (on : w.v a ∈ rows P) (start : w.v a ∈ T P) (stop : w.v b ∈ rows P)
    (ne : block rows W P (w.v a) ≠ block rows W P (w.v b))
    (off : ∀ i, a ≤ i → i < b → w.r i ≠ P)
    (nd : (w.labels a b).Nodup) :
    r+4 ≤ b-a ∧ block rows W P (w.v b) < block rows W P (w.v a) := by
  have avoid : P ∉ w.labels a b := by
    intro m
    obtain ⟨j,aj,jb,e⟩ := w.mem_labels m
    exact off _ aj jb e
  have drop : block rows W P (w.v b) < block rows W P (w.v a) := by
    apply lt_of_not_ge
    intro bad
    have cmp : Before rows P (w.v a) (w.v b) :=
      ⟨on,stop,lt_of_not_ge fun ge => (lt_of_le_of_ne bad ne).not_ge (Nat.div_le_div_right ge)⟩
    exact (w.segment ab bl).forbidden nd avoid cmp (by rw [List.length_ofFn]; have := w.small; omega) h.free
  refine ⟨?_,drop⟩
  by_contra! short
  apply h.silent
  refine ⟨_,_,start,_,_,w.segment ab bl,nd,avoid,by rw [List.length_ofFn]; omega,stop,drop,?_⟩
  intro j hit
  obtain ⟨i,_,ib,e⟩ := w.mem_labels (show j ∈ w.labels a b from hit)
  rw [← e]
  exact ⟨_,w.hit i (by omega)⟩

theorem spacing {a b : ℕ} (ab : a < b) (bl : b < w.l) (eq : w.r a = w.r b) :
    a+r+5 ≤ b := by
  by_contra! lt
  have last := (w.step b bl).1
  rw [← eq] at last
  have ne := w.apart a b ab bl eq
  rw [w.same a (by omega)] at ne
  have away (j : ℕ) (aj : a+1 ≤ j) (jb : j < b) : w.r j ≠ w.r a := by
    intro e
    have := spacing aj (jb.trans bl) e.symm
    omega
  have distinct : (w.labels (a+1) b).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with ij|same|ji
    · have := spacing (by omega) (by omega) e
      omega
    · exact same
    have := spacing (by omega) (by omega) e.symm
    omega
  have := (h.gap w ab bl.le (w.step a (by omega)).2.1 (w.hit a (by omega)) last ne away distinct).1
  omega
termination_by b-a
decreasing_by all_goals omega

theorem short {a b : ℕ} (bl : b ≤ w.l) (len : b-a ≤ r+5) : (w.labels a b).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j e
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with ij|same|ji
  · have := h.spacing w (by omega) (by omega) e
    omega
  · exact same
  have := h.spacing w (by omega) (by omega) e.symm
  omega

end Quiet
end OnlineReachabilityPreservers.Cascade
