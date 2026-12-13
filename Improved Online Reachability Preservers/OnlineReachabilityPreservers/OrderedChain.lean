import OnlineReachabilityPreservers.OrderedLeg

/-! A reversible first step rules out a transitive triangle in either
arrival order. Removing short cycles handles the remaining orientation. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}

theorem Leg.miss (first : Leg rows mid kept h i x y) (base : Base rows kept k)
    (budget : 2*h+6 ≤ k) (ij : i ≠ j) (yz : Before kept j y z)
    (ai : a ≠ i) (aj : a ≠ j) (ax : x ∈ kept a) (az : z ∈ kept a) : False := by
  have xy := first.step
  have xz : x ≠ z := by
    rintro rfl
    exact listBefore_ne xy (base.one ij xy.1 yz.2.1 xy.2.1 yz.1)
  rcases listBefore_total (paths := kept) ax az xz with e | e
  · rcases lt_or_gt_of_ne aj with early|late
    · exact (first.flip 0 (by decide) az xz xy.1 le_rfl).clash base e yz early (by omega)
        (by simp; omega)
    exact base.free (by omega) (threeListBridge ij ai aj
      (base.lift xy) (base.lift yz) (base.lift e)) late
  exact base.cycle e (.cons xy (.single yz)) (by simp [ij]) (by simp [ai,aj]) (by simp)

structure Chain (rows mid kept : Fin p → List (Fin n))
    (h : ℕ) (i j a : Fin p) (x y z t : Fin n) : Prop where
  ij : i ≠ j
  early : a < j
  l : Leg rows mid kept h i x y
  m : Leg rows mid kept h j y z
  e : Before kept a z t

theorem Chain.ja (s : Chain rows mid kept h i j a x y z t) : j ≠ a := s.early.ne'

namespace Chain
variable (base : Base rows kept k) (budget : 2*h+6 ≤ k)
  (s : Chain rows mid kept h i j a x y z t) (w : Chain rows mid kept h b c d x u v t)
include base s

theorem apart : i ≠ a := by
  intro eq
  have zi := s.e.1
  rw [← eq] at zi
  exact listBefore_ne s.m.step (base.one s.ij s.l.step.2.1 s.m.step.1 zi s.m.step.2.1)

theorem prev : y ∉ kept a := by
  intro mem
  exact listBefore_ne s.m.step (base.one s.ja s.m.step.1 mem s.m.step.2.1 s.e.1)

include budget
theorem absent : x ∉ kept a := by
  intro hit
  exact s.l.miss base budget s.ij s.m.step (s.apart base).symm s.ja.symm hit s.e.1

include w
theorem outside : i ≠ c ∧ i ≠ d ∧ j ≠ d := by
  refine ⟨?_,?_,?_⟩
  · intro e
    have on := s.l.step.1
    rw [e] at on
    exact listBefore_ne w.l.step (base.one w.ij w.l.step.1 on w.l.step.2.1 w.m.step.1)
  · intro e
    exact w.absent base budget (e ▸ s.l.step.1)
  intro e
  have on := w.e.2.1
  rw [← e] at on
  exact listBefore_ne s.e (base.one s.ja s.m.step.2.1 s.e.1 on s.e.2.1)

end Chain
end OnlineReachabilityPreservers.OrderedExpansion
