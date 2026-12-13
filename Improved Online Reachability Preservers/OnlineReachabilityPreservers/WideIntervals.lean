import OnlineReachabilityPreservers.WideDescent

/-! Count an interval only if every exact path count from one
power of two to the next succeeds throughout the vertex range. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Wide
open Finset
variable {n p k X q j : ℕ}

def Interval (n k X j : ℕ) : Prop :=
  ∀ v t : ℕ, n ≤ v → 32*v ≤ 33*n → 2^j ≤ t → t ≤ 2^(j+1) → FullFrozenAt v t k X

open Classical in
noncomputable def scales (n P k X : ℕ) : Finset ℕ :=
  (range P).filter fun j => 2^(j+1) ≤ P ∧ Interval n k X j

theorem mem {P : ℕ} : j ∈ scales n P k X ↔ 2^(j+1) ≤ P ∧ Interval n k X j := by
  classical
  simp only [scales,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨by have := Nat.lt_two_pow_self (n:=j+1);omega,h⟩⟩

theorem monotone {P Q : ℕ} (le : P ≤ Q) : scales n P k X ⊆ scales n Q k X := by
  intro i hi
  obtain ⟨h,ok⟩ := mem.mp hi
  exact mem.mpr ⟨h.trans le,ok⟩

theorem step (fit : q ≤ p) (pos : 0 < q) (ok : Box n q k X) :
    (scales n (4*(q/2)) k X).card + 1 ≤ (scales n (4*p) k X).card := by
  let j := Nat.log 2 q + 1
  have low : q < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have high : 2^j ≤ 2*q := by
    rw [show j = Nat.log 2 q + 1 from rfl,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pos.ne')
  have upper : 2^(j+1) ≤ 4*q := by rw [pow_succ];omega
  have mark : j ∈ scales n (4*p) k X :=
    mem.mpr ⟨by omega,fun v t hv limit lo hi => ok v t hv limit (by omega) (hi.trans upper)⟩
  have fresh : j ∉ scales n (4*(q/2)) k X := by
    intro h
    have small := (mem.mp h).1
    rw [pow_succ] at small
    omega
  have sub := insert_subset mark (monotone (n:=n) (k:=k) (X:=X)
    (show 4*(q/2) ≤ 4*p by omega))
  simpa only [card_insert_of_notMem fresh] using card_le_card sub

end OnlineReachabilityPreservers.Wide
