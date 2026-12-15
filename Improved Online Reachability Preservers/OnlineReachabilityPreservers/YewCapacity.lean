import OnlineReachabilityPreservers.YewHoles

/-! Two bounds for the number of disjoint triangles charged to one region. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {L : Type} {f : L → Corner rows}

theorem Packed.square (h : Packed f) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    (R : Region rows) (s : Finset L) (inside : ∀ a ∈ s, R.has (f a)) :
    s.card ^ 2 ≤ R.middle.card * ((holes R).card + s.card) := by
  let d := fun y => (s.filter fun a => (f a).y = y).card
  obtain ⟨total,count⟩ := moments f s R.middle (fun a ha => R.inside _ (inside a ha))
  have cs : (∑ y ∈ R.middle, d y)^2 ≤ R.middle.card * ∑ y ∈ R.middle, (d y)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) R.middle (fun _ => 1) d
  unfold d at cs
  rw [total,count] at cs
  exact cs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (h.inject one free R s inside) _))

theorem box_square (h : Packed f) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    (X Y Z : Finset (Fin n)) (s : Finset L)
    (inside : ∀ a ∈ s, (f a).x ∈ X ∧ (f a).y ∈ Y ∧ (f a).z ∈ Z) :
    s.card ^ 2 ≤ Y.card * (X.card * Z.card + s.card) :=
  (h.square one free (box rows X Y Z) s inside).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (box_bound ..) _))

theorem tangent (d k : ℕ) : 2*k*d + d ≤ d^2 + k*(k+1) := by
  rcases le_or_gt d k with h|h
  · nlinarith [Nat.mul_le_mul h h]
  · nlinarith [Nat.mul_le_mul (show k+1 ≤ d from h) (show k+1 ≤ d from h)]

theorem Packed.bound (h : Packed f) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    (R : Region rows) (s : Finset L) (inside : ∀ a ∈ s, R.has (f a)) (k : ℕ) :
    2*k*s.card ≤ (holes R).card + R.middle.card * (k*(k+1)) := by
  let d := fun y => (s.filter fun a => (f a).y = y).card
  obtain ⟨total,count⟩ := moments f s R.middle (fun a ha => R.inside _ (inside a ha))
  have lin := sum_le_sum (s := R.middle) fun y _ => tangent (d y) k
  unfold d at lin
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,total,count,sum_const,smul_eq_mul] at lin
  have inj := h.inject one free R s inside
  omega

end OnlineReachabilityPreservers.Yew
