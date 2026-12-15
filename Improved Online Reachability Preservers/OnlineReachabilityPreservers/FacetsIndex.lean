import OnlineReachabilityPreservers.FacetsBands

/-! Simultaneous bounds for arbitrary indexed half-three-free input. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ}

theorem indexed (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M) (big : max n p ≤ M)
    (paths : Fin p → List (Fin n)) (ss : ∀ i, (paths i).Nodup)
    (hf : HalfBridgeFree (Before paths) 3) :
    Bands (max n p) (min n p) (∑ i, (paths i).length) (5632*M) := by
  let a := max n p
  let b := min n p
  let H := ∑ i, (paths i).length
  let Z := 512*M
  have cap : H ≤ 11*Z ∨ H^3 ≤ 11^3*(a*b)^2 := by
    rcases half_three_mass_cubic_or_linear paths ss hf le_rfl with low|high
    · left
      unfold H Z
      omega
    right
    have eq : a*b = n*p := by
      unfold a b
      rcases le_total n p with e|e
      · rw [max_eq_right e,min_eq_left e,mul_comm]
      rw [max_eq_left e,min_eq_right e]
    rw [eq]
    exact high.trans (Nat.mul_le_mul_right _ (by decide))
  have lift {c v r : ℕ} (small : c ≤ 512) (h : v ≤ (c*M)^r) : v ≤ Z^r :=
    h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right M small) _)
  rw [show 5632*M = 11*Z by unfold Z; ring]
  constructor
  · intro e
    have q : a^2*b^5 ≤ Z^5 := by
      rcases full_three_quadratic_scale hn hp top with x|x
      · exact (Nat.mul_le_mul_left (a^2) e).trans
          ((show a^2*a^4 = a^6 by ring).le.trans (lift (by decide) x))
      exact lift (by decide) x
    exact scaled (h := 5) (l := 3) cap e q (by unfold a b; ring) rfl
  · intro e
    exact scaled (h := 4) (l := 3) cap e (lift (by decide) (quadratic hn hp top e))
      (by unfold a b; ring) rfl
  · intro e
    have h : a^3*b^8 ≤ Z^8 := by
      rcases Weave.hermitian hn hp top with x|x
      · exact (Nat.mul_le_mul_left (a^3) e).trans
          ((show a^3*a^7 = a^10 by ring).le.trans x)
      exact x
    exact scaled (h := 8) (l := 3) cap e h (by unfold a b; ring) rfl
  · intro e
    exact scaled (h := 7) (l := 3) cap e (lift (by decide) (hermitian hn hp top e))
      (by unfold a b; ring) rfl
  exact scaled (h := 1) (l := 1) cap ((min_le_left n p).trans (le_max_left n p))
    (lift (by decide) (cube hn hp top)) (by unfold a b; ring) rfl

end OnlineReachabilityPreservers.Facets
