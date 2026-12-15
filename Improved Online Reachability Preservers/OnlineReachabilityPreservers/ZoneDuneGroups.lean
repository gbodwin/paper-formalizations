import OnlineReachabilityPreservers.ZoneDuneCover

/-! A second reserve meets at least half the successor groups, except for a small total weight. No independence between groups or vertices is assumed. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

variable {α β : Type*} [Fintype α] [DecidableEq α]

def hits (S : Fin (2*L) → Finset α) (f : α → Fin 100) :=
  univ.filter fun t => ∃ c ∈ S t, f c = 0

theorem tail_failure (pos : 0 < L) (S : Fin (2*L) → Finset α)
    (large : ∀ t, (S t).card = 1000) :
    5000 * (∑ f : α → Fin 100, if (hits S f).card < L then 1 else 0 : ℕ) ≤
      Fintype.card (α → Fin 100) := by
  let fee (f : α → Fin 100) (t) := if ∀ x ∈ S t, f x ≠ 0 then 1 else 0
  have bound (f : α → Fin 100) (_ : f ∈ univ) :
      L * (if (hits S f).card < L then 1 else 0) ≤ ∑ t, fee f t := by
    split
    · have e : ∑ t, fee f t = (univ \ hits S f).card := by
        have r : univ \ hits S f = univ.filter fun t => ∀ x ∈ S t, f x ≠ 0 := by
          ext t
          simp [hits]
        rw [r,card_eq_sum_ones,sum_filter]
      rw [e,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,mul_one]
      omega
    simp
  have total := sum_le_sum bound
  rw [← mul_sum,sum_comm (s := univ) (t := univ) (f := fee)] at total
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*L)
  rw [show ∀ v : ℕ, 2*L*(5000*v)=10000*(L*v) from fun _ => by ring]
  refine (Nat.mul_le_mul_left 10000 total).trans ?_
  rw [mul_sum]
  exact (sum_le_sum fun t _ => missed_hundred (S t) (large t)).trans_eq (by simp)

theorem groups (pos : 0 < L) (weight : α → ℕ) (H : Finset β) (degree : β → ℕ)
    (S : β → Fin (2*L) → Finset α) (large : ∀ y ∈ H, ∀ t, (S y t).card = 1000) :
    ∃ f : α → Fin 100,
      5000 * ((∑ i, if f i = 0 then weight i else 0) +
        ∑ y ∈ H, if (hits (S y) f).card < L then degree y else 0) ≤
      50 * (∑ i, weight i) + ∑ y ∈ H, degree y := by
  let N := Fintype.card (α → Fin 100)
  let cost (f : α → Fin 100) := ∑ i, if f i = 0 then weight i else 0
  let fee (f : α → Fin 100) (y) := if (hits (S y) f).card < L then degree y else 0
  have a : 100 * ∑ f, cost f = (∑ i, weight i) * N := reserved (by decide) weight
  have b (y) (hy : y ∈ H) : 5000 * ∑ f, fee f y ≤ degree y * N := by
    refine le_trans ?_ (Nat.mul_le_mul_left (degree y) (tail_failure pos _ (large y hy)))
    rw [mul_left_comm (degree y),mul_sum _ _ (degree y)]
    simp [fee]
  apply average (γ := α → Fin 100)
  change (∑ f, 5000 * (cost f + ∑ y ∈ H, fee f y)) ≤ _ * N
  rw [← mul_sum,sum_add_distrib,mul_add,show 5000 = 50 * 100 by rfl,
    mul_assoc 50 100,a,sum_comm (s := univ) (t := H),mul_sum]
  refine (Nat.add_le_add_left (sum_le_sum b) _).trans_eq ?_
  rw [← sum_mul]
  ring

end OnlineReachabilityPreservers.Detour.Dune
