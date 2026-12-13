import OnlineReachabilityPreservers.ReturnStartsReserve

/-! The first two landings in a decreasing chain are determined by
the first block and the last row label. It suffices to have a return
in the original family from each landing used on the first row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.AllCrossings
open Finset Detour OrderedExpansion NarrowBudget
open HalfCrossing (Cross block)
local notation "Before" => SourceAudit.BeforeIn
variable {n p k W h : ℕ} {src kept : Fin p → List (Fin n)}
  {i j a c : Fin p} {x y z u v : Fin n}

theorem Ready.reverse (supply : Ready src kept W h) (sub : ∀ i, (kept i).Sublist (src i))
    (hit : u ∈ kept i) (stop : y ∈ kept i) (target : v ∈ kept a) (ne : y ≠ v)
    (eq : block src W i u = block src W i y) :
    Trail src kept kept v u y [0,i.val+2] (h+1) := by
  obtain ⟨b,labels,S,walk,nd,len,on,lt,dead,absent⟩ := supply hit
  rw [eq] at lt
  have step : Before src i b y :=
    ⟨on,(sub i).subset stop,lt_of_not_ge fun le => lt.not_ge (Nat.div_le_div_right le)⟩
  have left : Trail src kept kept v u b [0] h := by
    intro _
    refine ⟨_,walk.mono (fun {_ _ _} e => e) ?_,nd,len,?_⟩
    · rintro j w m rfl
      exact absent _ _ target m
    intro j m
    simp [code,dead j m]
  have right : Trail src kept kept v b y [i.val+2] 1 := by
    intro _
    exact ⟨_,.cons ⟨step,ne⟩ (.nil _),by simp,le_rfl,by simp [active (mid := kept) hit]⟩
  exact left.join right

structure Landing (kept : Fin p → List (Fin n)) (i j a : Fin p) (y z : Fin n) : Prop where
  early : a < j
  prior : j < i
  first : y ∈ kept i
  step : Before kept j y z
  last : z ∈ kept a

variable (base : Support src kept k) (sub : ∀ i, (kept i).Sublist (src i))
  (supply : Ready src kept W h) (budget : h+4 ≤ k)
  (s : Landing kept i j a y z) (r : Landing kept i c a u v)
include base sub supply budget s r

theorem conflict (eq : block src W i u = block src W i y) (different : j ≠ c)
    (order : (z = v ∧ j < c) ∨ Before kept a z v) : False := by
  have ij := s.prior.ne'
  have ic := r.prior.ne'
  have ia := (s.early.trans s.prior).ne'
  have ja := s.early.ne'
  have ca := r.early.ne'
  have yv : y ≠ v := by
    intro e
    have vu : v = u := base.one ic (e ▸ s.first) r.step.2.1 r.first r.step.1
    exact listBefore_ne r.step vu.symm
  have back := supply.reverse sub r.first s.first r.last yv eq
  rcases order with ⟨rfl,early⟩|zv
  · exact NarrowBudget.clash back base s.step r.step early (by omega) (by simp [Fin.val_inj]; grind only)
  exact NarrowBudget.clash (back.join (base.go s.step (listBefore_ne zv))) base zv r.step
    r.early (by omega) (by simp [Fin.val_inj]; grind only)

theorem label (eq : block src W i u = block src W i y) : y = u ∧ j = c ∧ z = v := by
  have mid : j = c := by
    by_contra diff
    by_cases zv : z = v
    · rcases lt_or_gt_of_ne diff with lt|lt
      · exact conflict base sub supply budget s r eq diff (.inl ⟨zv,lt⟩)
      exact conflict base sub supply budget r s eq.symm (Ne.symm diff) (.inl ⟨zv.symm,lt⟩)
    rcases listBefore_total (paths := kept) s.last r.last zv with e|e
    · exact conflict base sub supply budget s r eq diff (.inr e)
    exact conflict base sub supply budget r s eq.symm (Ne.symm diff) (.inr e)
  subst c
  exact ⟨base.one s.prior.ne' s.first s.step.1 r.first r.step.1,rfl,
    base.one s.early.ne' s.step.2.1 s.last r.step.2.1 r.last⟩

end OnlineReachabilityPreservers.AllCrossings
