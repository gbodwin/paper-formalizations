import OnlineReachabilityPreservers.FacetsLiteral

/-! Three disjoint regions where a proposed positive comparison factor could fail. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset
variable {a b H Y R r U V : ℕ}

theorem Bound.gap (v : 0 < V) (h : Bound H Y r U V) (pr : 0 < r)
    (bad : Y*R < H) : V*R^r < U := by
  by_contra! le
  have clash : V*(Y*R)^r < V*H^r :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left bad pr.ne') v
  exact clash.not_ge (le_trans h (by
    rw [mul_comm Y R,mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ le))

def Windows (a b R : ℕ) : Prop :=
  b^5*R^15 < a^4 ∨
  (a^4*R^12 < b^5 ∧ b^8*R^24 < a^7) ∨
  (a^7*R^21 < b^8 ∧ b*R^3 < a)

theorem Bands.windows (h : Bands a b H Y) (ha : 0 < a) (hb : 0 < b)
    (bad : Y*R < H) : Windows a b R := by
  rcases le_total (b^5) (a^4) with t|t
  · exact .inl ((h.thin t).gap (by positivity) (by decide) bad)
  rcases le_total (b^8) (a^7) with u|u
  · exact .inr (.inl ⟨(h.quad t).gap (by positivity) (by decide) bad,
      (h.left u).gap (by positivity) (by decide) bad⟩)
  exact .inr (.inr ⟨(h.right u).gap (by positivity) (by decide) bad,
    h.cube.gap hb (by decide) bad⟩)

theorem Bands.compare (h : Bands a b H Y) (ha : 0 < a) (hb : 0 < b)
    (covered : ¬ Windows a b R) : H ≤ Y*R :=
  le_of_not_gt fun high => covered (h.windows ha hb high)

theorem disjoint (pos : 0 < R) :
    (b^5*R^15 < a^4 → ¬ a^4*R^12 < b^5) ∧
    (b^8*R^24 < a^7 → ¬ a^7*R^21 < b^8) ∧
    (b^5*R^15 < a^4 → ¬ a^7*R^21 < b^8) := by
  have step {u v i : ℕ} (h : u*R^i < v) : u < v :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos pos _)) h
  refine ⟨fun h g => (step h).asymm (step g),fun h g => (step h).asymm (step g),?_⟩
  intro h g
  have u := Nat.pow_lt_pow_left (step h) (by decide : 7 ≠ 0)
  have v := Nat.pow_lt_pow_left (step g) (by decide : 4 ≠ 0)
  have l := u.trans (by rw [← pow_mul, mul_comm, pow_mul];exact v : (a^4)^7 < (b^8)^4)
  rw [← pow_mul,← pow_mul] at l
  have pb : 0 < b := by
    by_contra! z
    simp [show b = 0 by omega] at l
  exact l.not_ge (Nat.pow_le_pow_right pb (by decide))
end OnlineReachabilityPreservers.Facets
