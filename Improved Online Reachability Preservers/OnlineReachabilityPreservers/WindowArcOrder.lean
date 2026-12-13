import OnlineReachabilityPreservers.WindowArc

/-! Order restrictions on two triangles sharing specified path labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
variable (base : Support src rows 6)
  (s : Exposed src rows W i j a x y z)
include base s

/-- Every inactive return lands after the start of the crossing,
even if the return was chosen independently of the triangle. -/
theorem landing_after (win : Window src rows i y m) : Before src i x m := by
  have tri := s.1.1
  have ij := tri.ij
  have ai := tri.ai
  have aj := tri.aj
  have xm : x ≠ m := fun e => win.away (e ▸ tri.first.1)
  rcases listBefore_total (paths := src) (base.lift tri.first).1 win.back.1 xm with e|e
  · exact e
  have back := win.reverse tri.last.2.1 e (listBefore_ne tri.direct)
  exact (NarrowBudget.clash back base tri.direct tri.last s.1.2.2
    (by decide) (by simp [Fin.val_inj]; grind only)).elim

/-- For fixed first and last paths, the terminal cannot increase
strictly with the start. The return here is on the direct path. -/
theorem reverse_order (sub : ∀ i, (rows i).Sublist (src i)) (ready : Ready src rows W 2)
    (r : Exposed src rows W i j b w y v) (lt : Before rows i x w) :
    ¬ Before rows j z v := by
  intro zv
  have ij := s.1.1.ij
  have ai := s.1.1.ai
  have aj := s.1.1.aj
  have bi := r.1.1.ai
  have bj := r.1.1.aj
  have ab : a ≠ b := by
    intro eq
    subst b
    exact listBefore_ne lt (base.one ai s.1.1.direct.1 lt.1 r.1.1.direct.1 lt.2.1)
  have xv : x ≠ v := by
    rintro rfl
    exact listBefore_ne s.1.1.first (base.one ij lt.1 zv.2.1 s.1.1.first.2.1 s.1.1.last.1)
  have back := ready.reverse sub s.1.1.direct.2.1 s.1.1.direct.1 zv.2.1 xv s.2.2.2.2.symm
  exact NarrowBudget.clash (back.join (base.go lt (listBefore_ne r.1.1.direct))) base
    r.1.1.direct zv r.1.2.2 (by decide) (by simp [Fin.val_inj]; grind only)

/-- For fixed first and direct paths, the y-order on the first path
is followed on the direct path, with ties resolved by arrival order. -/
theorem forward_order (r : Exposed src rows W i c a w u v) (lt : Before rows i y u) :
    Before rows a z v ∨ (z = v ∧ j < c) := by
  have ij := s.1.1.ij
  have ic := r.1.1.ij
  have ia := s.1.1.ai
  have ja := s.1.1.aj
  have ca := r.1.1.aj
  have jc : j ≠ c := by
    rintro rfl
    exact listBefore_ne lt (base.one ij lt.1 s.1.1.last.1 lt.2.1 r.1.1.last.1)
  have uz : u ≠ z := by
    rintro rfl
    exact listBefore_ne lt (base.one ij lt.1 s.1.1.last.1 lt.2.1 s.1.1.last.2.1)
  have go : Trail src rows rows z y u [i.val+2] 1 := base.go lt uz
  by_cases eq : z = v
  · subst v
    rcases lt_or_gt_of_ne jc with early|early
    · exact .inr ⟨rfl,early⟩
    exact (NarrowBudget.clash go base r.1.1.last s.1.1.last early
      (by decide) (by simp [Fin.val_inj]; grind only)).elim
  rcases listBefore_total (paths := rows) s.1.1.direct.2.1 r.1.1.direct.2.1 eq with e|e
  · exact .inl e
  exact (NarrowBudget.clash (go.join (base.go r.1.1.last (Ne.symm eq))) base e s.1.1.last
    s.1.2.2 (by decide) (by simp [Fin.val_inj]; grind only)).elim

end OnlineReachabilityPreservers.LastArc
