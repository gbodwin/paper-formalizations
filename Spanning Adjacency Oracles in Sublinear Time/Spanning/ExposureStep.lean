import Spanning.ExposureMass

namespace Spanning.Lower.Exposure
open Finset
variable {X Y R : Type} [DecidableEq R] {d t : ℕ}

theorem account {x y a b c e u v r s : ℕ}
    (xsum : a+u = x) (ysum : b+v = y) (hx : d*u ≤ x) (hy : d*v ≤ y)
    (first : r ≤ c+u) (second : e ≤ s) (small : c ≤ x)
    (g : d*c*b ≤ d*e*a+t*a*b) : d*r*y ≤ d*s*x+(t+2)*x*y := by
  have ax : a ≤ x := by omega
  have by' : b ≤ y := by omega
  have g' := g.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ second) ax)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ ax) by'))
  have m : d*c*v ≤ x*y :=
    calc
      _ = c*(d*v) := by ring
      _ ≤ _ := Nat.mul_le_mul small hy
  have n : d*u*y ≤ x*y := Nat.mul_le_mul_right _ hx
  have l : d*r*y ≤ d*c*b+d*c*v+d*u*y := by
    apply (Nat.mul_le_mul_right y (Nat.mul_le_mul_left d first)).trans
    rw [← ysum]
    exact le_of_eq (by ring)
  linarith

/-- The good reply labels are common and equiprobable. Their total
probabilities may differ. Only the unmatched mass is charged. -/
theorem one_step (S : Finset X) (T : Finset Y) (f : X → R) (g : Y → R)
    (U : Finset R) (A : X → Bool) (B : Y → Bool) {a b : ℕ}
    (left : ∀ r ∈ U, (part S f r).card = a) (right : ∀ r ∈ U, (part T g r).card = b)
    (x : d*(bad S f U).card ≤ S.card) (y : d*(bad T g U).card ≤ T.card)
    (step : ∀ r ∈ U, d*yes (part S f r) A*b ≤ d*yes (part T g r) B*a+t*a*b) :
    d*yes S A*T.card ≤ d*yes T B*S.card + (t+2)*S.card*T.card := by
  have h := sum_le_sum step
  simp only [sum_add_distrib,← sum_mul,← mul_sum,yes_good,sum_const,nsmul_eq_mul,
    Nat.cast_id] at h
  apply account (split S f U) (split T g U) x y (yes_split S f U A)
    (show yes (good T g U) B ≤ yes T B from
      card_le_card (fun _ m => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩))
    ((card_filter_le ..).trans (card_filter_le ..))
  rw [size_good S f U left,size_good T g U right]
  linarith [Nat.mul_le_mul_left U.card h]

end Spanning.Lower.Exposure
