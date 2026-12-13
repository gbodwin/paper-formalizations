import OnlineReachabilityPreservers.OrderedChain

/-! Resolve two routes meeting at their last vertex. With a common
last row, compare the penultimate vertices on it. If they coincide,
use the later of the two middle rows as the river. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
namespace Chain
variable (base : Base rows kept k) (budget : 2*h+6 ≤ k)
  (s : Chain rows mid kept h i j a x y z t) (w : Chain rows mid kept h b c d x u v t)
include base s w budget

theorem sameLast (last : a = d) (different : j ≠ c)
    (order : (z = v ∧ j < c) ∨ Before kept a z v) : False := by
  subst d
  obtain ⟨ic,ia,ja⟩ := s.outside base budget w
  obtain ⟨bj,ba,ca⟩ := w.outside base budget s
  have ij := s.ij
  have bc := w.ij
  have xv : x ≠ v := fun eq => s.absent base budget (eq.symm ▸ w.e.1)
  have yv : y ≠ v := fun eq => s.prev base (eq.symm ▸ w.e.1)
  by_cases ib : i = b
  · subst b
    have back := w.l.flip 0 (by decide) w.e.1 yv s.l.step.2.1
      s.l.step.2.2.le
    rcases order with ⟨rfl,early⟩|zv
    · exact back.clash base s.m.step w.m.step early (by omega) (by simp [Fin.val_inj]; grind only)
    exact (back.join (base.go s.m.step (listBefore_ne zv))).clash base zv w.m.step
      w.early (by omega) (by simp [Fin.val_inj]; grind only)
  have back := w.l.flip 0 (by decide) w.e.1 xv w.l.step.1 le_rfl
  have first := back.join (base.go s.l.step yv)
  rcases order with ⟨rfl,early⟩|zv
  · exact first.clash base s.m.step w.m.step early (by omega) (by simp [Fin.val_inj]; grind only)
  exact (first.join (base.go s.m.step (listBefore_ne zv))).clash base zv w.m.step
    w.early (by omega) (by simp [Fin.val_inj]; grind only)

theorem otherLast (early : a < d) (jc : j ≠ c) : False := by
  obtain ⟨ic,id,jd⟩ := s.outside base budget w
  obtain ⟨bj,ba,ca⟩ := w.outside base budget s
  have ij := s.ij
  have ja := s.ja
  have ia := s.apart base
  have bc := w.ij
  have cd := w.ja
  have bd := w.apart base
  have xt : x ≠ t := fun eq => s.absent base budget (eq.symm ▸ s.e.2.1)
  have yt : y ≠ t := fun eq => s.prev base (eq.symm ▸ s.e.2.1)
  have ut : u ≠ t := fun eq => w.prev base (eq.symm ▸ w.e.2.1)
  have back := w.m.flip 0 (by decide) w.e.2.1 ut w.m.step.1 le_rfl
  by_cases ib : i = b
  · subst b
    have back' := w.l.flip 1 le_rfl w.e.2.1 yt s.l.step.2.1
      s.l.step.2.2.le
    exact ((back.join back').join (base.go s.m.step (listBefore_ne s.e))).clash
      base s.e w.e early (by omega) (by simp [Fin.val_inj]; grind only)
  have back' := w.l.flip 1 le_rfl w.e.2.1 xt w.l.step.1 le_rfl
  exact (((back.join back').join (base.go s.l.step yt)).join
    (base.go s.m.step (listBefore_ne s.e))).clash base s.e w.e early (by omega) (by simp [Fin.val_inj]; grind only)

end Chain
end OnlineReachabilityPreservers.OrderedExpansion
