import OnlineReachabilityPreservers.CragReturn

/-! Resolve collisions with competing incoming paths, even when
the competitor was removed by the selection. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crag
open Finset Detour LastArc HalfCrossing NarrowBudget AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a b c d e : Fin p} {x y z t v m : Fin n}
variable (one : Unique src) (free : HalfBridgeFree (Before src) 6)
    (P : Peak src x y z a j) (Q : Peak src x y t b c) (R : Back src x z a j v m d e)

include one P Q in
theorem cross_labels : a ≠ c ∧ j ≠ b := by
  constructor
  · rintro rfl
    exact listBefore_ne Q.left (one Q.early.ne Q.left.1 P.left.1 Q.left.2.1 Q.right.2.1)
  rintro rfl
  exact listBefore_ne Q.right (one Q.early.ne' Q.right.1 P.right.1 Q.right.2.1 Q.left.2.1)

include one free P Q in
theorem common_left (eq : a = b) : j = c := by
  subst b
  by_contra ne
  by_cases same : z = t
  · subst t
    exact listBefore_ne P.right (one ne P.right.1 Q.right.1 P.right.2.1 Q.right.2.1)
  rcases listBefore_total (paths := src) P.left.2.1 Q.left.2.1 same with h|h
  · exact exclude free P.right h Q.right P.early.ne' ne Q.early
  exact exclude free Q.right h P.right Q.early.ne' (Ne.symm ne) P.early

include one P Q R in
theorem left_clear : b ≠ d ∧ b ≠ e ∧ t ≠ m := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact listBefore_ne P.left (one R.da Q.left.1 P.left.1 R.first.1 P.left.2.1)
  · rintro rfl
    exact listBefore_ne R.land (one R.ea R.next.2.1 R.land.1 Q.left.1 P.left.1)
  rintro rfl
  by_cases eq : b = a
  · subst b
    exact R.land.2.2.not_ge Q.left.2.2.le
  exact listBefore_ne Q.left (one eq Q.left.1 P.left.1 Q.left.2.1 R.land.1)

include one free P Q R in
/-- If the second return row were the competing right row, its
landing would have to be both before and after y. -/
theorem right_clear : c ≠ d ∧ c ≠ e := by
  constructor
  · rintro rfl
    exact listBefore_ne P.right (one R.dj Q.right.1 P.right.1 R.first.1 P.right.2.1)
  rintro rfl
  have ab : a ≠ b := fun h => R.ej (common_left one free P Q h).symm
  have my : m ≠ y := by
    rintro rfl
    exact listBefore_ne P.right (one P.early.ne R.land.1 P.right.1 P.left.2.1 P.right.2.1)
  rcases listBefore_total (paths := src) R.next.2.1 Q.right.1 my with h|h
  · exact exclude free R.land Q.left
      ⟨h.1,Q.right.2.1,h.2.2.trans Q.right.2.2⟩ ab R.ea.symm Q.early
  exact exclude free h ⟨R.land.1,P.left.2.1,R.land.2.2.trans P.left.2.2⟩ P.right R.ea R.ej P.early

end OnlineReachabilityPreservers.Crag
