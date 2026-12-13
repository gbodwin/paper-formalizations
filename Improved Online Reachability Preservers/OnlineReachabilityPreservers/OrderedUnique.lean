import OnlineReachabilityPreservers.OrderedMeet

/-! The endpoints recover all three rows and both interior vertices. -/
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

theorem unique : i = b ∧ y = u ∧ j = c ∧ z = v ∧ a = d := by
  have middle : j = c := by
    by_contra jc
    rcases lt_trichotomy a d with ad|eq|da
    · exact s.otherLast base budget w ad jc
    · subst d
      by_cases zv : z = v
      · rcases lt_or_gt_of_ne jc with lt|lt
        · exact s.sameLast base budget w rfl jc (.inl ⟨zv,lt⟩)
        exact w.sameLast base budget s rfl (Ne.symm jc) (.inl ⟨zv.symm,lt⟩)
      rcases listBefore_total (paths := kept) s.e.1 w.e.1 zv with e|e
      · exact s.sameLast base budget w rfl jc (.inr e)
      exact w.sameLast base budget s rfl (Ne.symm jc) (.inr e)
    exact w.otherLast base budget s da (Ne.symm jc)
  subst c
  have yu : y = u := by
    by_contra ne
    have ib : i ≠ b := by
      rintro rfl
      exact ne (base.one s.ij s.l.step.2.1 s.m.step.1 w.l.step.2.1 w.m.step.1)
    rcases listBefore_total (paths := kept) s.m.step.1 w.m.step.1 ne with e|e
    · exact s.l.miss base budget s.ij e ib.symm w.ij w.l.step.1 w.l.step.2.1
    exact w.l.miss base budget w.ij e ib s.ij s.l.step.1 s.l.step.2.1
  subst u
  have ib : i = b := by
    by_contra ne
    exact listBefore_ne s.l.step (base.one ne s.l.step.1 w.l.step.1 s.l.step.2.1 w.l.step.2.1)
  have zv : z = v := by
    by_contra ne
    have ad : a ≠ d := by
      rintro rfl
      exact ne (base.one s.ja s.m.step.2.1 s.e.1 w.m.step.2.1 w.e.1)
    rcases listBefore_total (paths := kept) s.m.step.2.1 w.m.step.2.1 ne with e|e
    · exact (w.m.shorten e s.m.step.2.2.le).miss base budget w.ja w.e s.ja.symm ad s.e.1 s.e.2.1
    exact (s.m.shorten e w.m.step.2.2.le).miss base budget s.ja s.e w.ja.symm ad.symm w.e.1 w.e.2.1
  subst v
  refine ⟨ib,rfl,rfl,rfl,?_⟩
  by_contra ne
  exact listBefore_ne s.e (base.one ne s.e.1 w.e.1 s.e.2.1 w.e.2.1)

end Chain
end OnlineReachabilityPreservers.OrderedExpansion
