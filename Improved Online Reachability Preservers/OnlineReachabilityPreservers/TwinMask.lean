import OnlineReachabilityPreservers.BeaconAverage

/-! Tensor two independent records so the four-label mask estimate can be
used when only two labels per record need to be active. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Finset Ledger
variable {I R T : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype T]

theorem pairs (A B : T → Finset I) (key : T → R) {h : ℕ} (pos : 0 < h)
    (small : ∀ t, (A t).card ≤ 2) (few : ∀ t, (B t).card ≤ h) (off : ∀ t, Disjoint (A t) (B t))
    (unique : ∀ f t u, See f (A t) (B t) → See f (A u) (B u) → key t = key u → t = u) :
    Fintype.card T ≤ 23*h^2 * Fintype.card R := by
  classical
  let a (v : T × T) := (A v.1).disjSum (A v.2)
  let b (v : T × T) := (B v.1).disjSum (B v.2)
  let k (v : T × T) := (key v.1,key v.2)
  have left (v) : (a v).card ≤ 4 := by
    simp only [a,card_disjSum]
    exact Nat.add_le_add (small _) (small _)
  have right (v) : 2*(b v).card ≤ 4*h := by
    simp only [b,card_disjSum]
    have := few v.1
    have := few v.2
    omega
  have apart (v) : Disjoint (a v) (b v) := by
    apply disjoint_left.mpr
    rintro (i|i) on out
    · exact disjoint_left.mp (off _) (inl_mem_disjSum.mp on) (inl_mem_disjSum.mp out)
    exact disjoint_left.mp (off _) (inr_mem_disjSum.mp on) (inr_mem_disjSum.mp out)
  have first (f) (v) (m : See f (a v) (b v)) : See (f ∘ Sum.inl) (A v.1) (B v.1) :=
    ⟨fun _ hit => m.1 _ (inl_mem_disjSum.mpr hit),fun _ hit => m.2 _ (inl_mem_disjSum.mpr hit)⟩
  have last (f) (v) (m : See f (a v) (b v)) : See (f ∘ Sum.inr) (A v.2) (B v.2) :=
    ⟨fun _ hit => m.1 _ (inr_mem_disjSum.mpr hit),fun _ hit => m.2 _ (inr_mem_disjSum.mpr hit)⟩
  let _ : NeZero (4*h) := ⟨by omega⟩
  have bound := Beacon.mask_count a b k (4*h) left right apart (fun f t u l r e =>
    Prod.ext (unique _ _ _ (first f t l) (first f u r) (Prod.mk.inj e).1)
      (unique _ _ _ (last f t l) (last f u r) (Prod.mk.inj e).2))
  simp only [Fintype.card_prod] at bound
  by_contra! bad
  have big := Nat.mul_self_lt_mul_self bad
  have slack : 2*(4*h)^4*(Fintype.card R*Fintype.card R) ≤
      23*h^2*Fintype.card R*(23*h^2*Fintype.card R) := by
    rw [show 2*(4*h)^4*(Fintype.card R*Fintype.card R) = 512*(h^4*Fintype.card R^2) by ring,
        show 23*h^2*Fintype.card R*(23*h^2*Fintype.card R) = 529*(h^4*Fintype.card R^2) by ring]
    exact Nat.mul_le_mul_right _ (by decide)
  exact big.not_ge (bound.trans slack)

end OnlineReachabilityPreservers.Detour.Twin
