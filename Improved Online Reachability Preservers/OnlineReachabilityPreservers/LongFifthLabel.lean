import OnlineReachabilityPreservers.SlenderCount

/-! A single reserved return suffices to distinguish the first
path as well, if all routes start at one vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LongFifth
open Finset Detour OrderedExpansion AllCrossings NarrowBudget
open HalfCrossing (block)
local notation "Before" => SourceAudit.BeforeIn
variable {n p h W : ℕ} {src kept : Fin p → List (Fin n)}
  {i j a b c : Fin p} {x y z u v : Fin n}

structure Start (src kept : Fin p → List (Fin n)) (W : ℕ)
    (i j a : Fin p) (x y z : Fin n) : Prop extends Landing kept i j a y z where
  lead : Before kept i x y
  same : block src W i x = block src W i y

variable (base : Support src kept (h+5)) (sub : ∀ i, (kept i).Sublist (src i))
  (supply : Ready src kept W h)
  (s : Start src kept W i j a x y z) (r : Start src kept W b c a x u v)
include base s

theorem miss : x ∉ kept j := by
  intro m
  exact listBefore_ne s.lead (base.one s.prior.ne' s.lead.1 m s.first s.step.1)

include r

theorem middle (diff : i ≠ b) : j ≠ c := by
  rintro rfl
  have yu : y ≠ u := by
    rintro rfl
    exact listBefore_ne s.lead (base.one diff s.lead.1 r.lead.1 s.first r.first)
  rcases listBefore_total (paths := kept) s.step.1 r.step.1 yu with f|f
  · exact base.free (by omega) (threeListBridge s.prior.ne' diff.symm r.prior.ne'
      (base.lift s.lead) (base.lift f) (base.lift r.lead)) r.prior
  exact base.free (by omega) (threeListBridge r.prior.ne' diff s.prior.ne'
    (base.lift r.lead) (base.lift f) (base.lift s.lead)) s.prior

include sub supply

theorem conflict (diff : i ≠ b)
    (order : (z = v ∧ j < c) ∨ Before kept a z v) : False := by
  have jc := middle base s r diff
  have ic : i ≠ c := fun eq => miss base r (eq ▸ s.lead.1)
  have bj : b ≠ j := fun eq => miss base s (eq ▸ r.lead.1)
  have ij := s.prior.ne'
  have bc := r.prior.ne'
  have ia := (s.early.trans s.prior).ne'
  have ba := (r.early.trans r.prior).ne'
  have ja := s.early.ne'
  have ca := r.early.ne'
  have xv : x ≠ v := fun eq => miss base r (eq.symm ▸ r.step.2.1)
  have yv : y ≠ v := fun eq =>
    listBefore_ne s.step (base.one ja s.step.1 (eq.symm ▸ r.last) s.step.2.1 s.last)
  have back := supply.reverse sub r.first r.lead.1 r.last xv r.same.symm
  have first := back.join (base.go s.lead yv)
  rcases order with ⟨rfl,early⟩|zv
  · exact NarrowBudget.clash first base s.step r.step early (by omega) (by simp [Fin.val_inj]; grind only)
  exact NarrowBudget.clash (first.join (base.go s.step (listBefore_ne zv))) base zv r.step
    r.early (by omega) (by simp [Fin.val_inj]; grind only)

theorem label : i = b ∧ y = u ∧ j = c ∧ z = v := by
  by_cases eq : i = b
  · subst b
    exact ⟨rfl,AllCrossings.label base sub supply (by omega) s.toLanding r.toLanding
      (r.same.symm.trans s.same)⟩
  exfalso
  by_cases zv : z = v
  · rcases lt_or_gt_of_ne (middle base s r eq) with lt|lt
    · exact conflict base sub supply s r eq (.inl ⟨zv,lt⟩)
    exact conflict base sub supply r s (Ne.symm eq) (.inl ⟨zv.symm,lt⟩)
  rcases listBefore_total (paths := kept) s.last r.last zv with e|e
  · exact conflict base sub supply s r eq (.inr e)
  exact conflict base sub supply r s (Ne.symm eq) (.inr e)

end OnlineReachabilityPreservers.LongFifth
