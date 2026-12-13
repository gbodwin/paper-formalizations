import OnlineReachabilityPreservers.OrderedTree
import OnlineReachabilityPreservers.NarrowBudgetSupport

/-! Count terminal row labels instead of endpoints. Two decreasing
chains with a common initial comparison source and first and last
rows agree up to their arrivals on the last row. Only one comparison
needs a return, so the input cutoff is exactly h+4. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open OrderedExpansion
local notation "Before" => SourceAudit.BeforeIn
variable {n p k h : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a c : Fin p} {x y z t u v w : Fin n}
variable (base : Support rows kept k) (budget : h+4 ≤ k)
  (s : Chain rows mid kept h i j a x y z t)
  (r : Chain rows mid kept h i c a x u v w)
include base budget s r

theorem conflict (left : j < i) (right : c < i) (different : j ≠ c)
    (order : (z = v ∧ j < c) ∨ Before kept a z v) : False := by
  have ij := s.ij
  have ic := r.ij
  have ia := (s.early.trans left).ne'
  have ja := s.ja
  have ca := r.ja
  have yv : y ≠ v := by
    intro eq
    have vu : v = u :=
      base.one ic (eq ▸ s.l.step.2.1) r.m.step.2.1 r.l.step.2.1 r.m.step.1
    exact listBefore_ne r.m.step vu.symm
  have back := r.l.flip 0 (by decide) r.e.1 yv s.l.step.2.1 s.l.step.2.2.le
  rcases order with ⟨rfl,early⟩|zv
  · exact clash back base s.m.step r.m.step early (by omega) (by simp [Fin.val_inj]; grind only)
  exact clash (back.join (base.go s.m.step (listBefore_ne zv))) base zv r.m.step
    r.early (by omega) (by simp [Fin.val_inj]; grind only)

theorem key (left : j < i) (right : c < i) : y = u ∧ j = c ∧ z = v := by
  have eq : j = c := by
    by_contra diff
    by_cases zv : z = v
    · rcases lt_or_gt_of_ne diff with lt|lt
      · exact conflict base budget s r left right diff (.inl ⟨zv,lt⟩)
      exact conflict base budget r s right left (Ne.symm diff) (.inl ⟨zv.symm,lt⟩)
    rcases listBefore_total (paths := kept) s.e.1 r.e.1 zv with e|e
    · exact conflict base budget s r left right diff (.inr e)
    exact conflict base budget r s right left (Ne.symm diff) (.inr e)
  subst c
  exact ⟨base.one s.ij s.l.step.2.1 s.m.step.1 r.l.step.2.1 r.m.step.1,rfl,
    base.one s.ja s.m.step.2.1 s.e.1 r.m.step.2.1 r.e.1⟩

end OnlineReachabilityPreservers.NarrowBudget
