import OnlineReachabilityPreservers.CedarGrid

/-! Exact unequal full-four budgets in both orientations for each odd prime. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
theorem models (q : ℕ) (prime : q.Prime) (large : 2 < q) :
    Grid (q^10) (q^8) (q^3) q ∧ Grid (q^8) (q^10) q (q^3) := by
  classical
  let : Fact (Nat.Prime q) := ⟨prime⟩
  let K := GaloisField q 3
  let : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = q^3 := Fintype.card_eq_nat_card.trans (GaloisField.card q 3 (by decide))
  let f := frobenius K q
  have h : Period f := prime_cycle card
  have odd : (2:K) ≠ 0 := by
    have nz : ((2:ℕ):K) ≠ 0 := (CharP.cast_eq_zero_iff K q 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) large)
    simpa using nz
  let e := (Fintype.equivFinOfCardEq card).symm
  have l := grid (long h e e.injective odd)
    (large.le.trans (Nat.le_self_pow (by decide : 3 ≠ 0) q))
  have s := grid (short (q := q) h odd) large.le
  have size : Fintype.card (Space f) = q^7 := space_size card
  have fixed : Fintype.card (Fixed f) = q := prime_size K q
  rw [size,fixed,show q^3*q^7 = q^10 by ring,show q*q^7 = q^8 by ring] at l
  rw [size,card,show q^3*q^7 = q^10 by ring,show q*q^7 = q^8 by ring] at s
  exact ⟨l,s⟩

end OnlineReachabilityPreservers.Cedar
