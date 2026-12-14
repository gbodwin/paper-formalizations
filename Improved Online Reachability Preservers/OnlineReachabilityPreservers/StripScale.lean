import OnlineReachabilityPreservers.StripBox
import OnlineReachabilityPreservers.HalfThreeUpstreamMass

/-! The sparse region enters the count with full credit. A nearly
flat step costs at most one bit after raising to the 96th power. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Strip
open Finset
open scoped Classical
variable {k n m a j H B : ℕ}

noncomputable def scales (k n m : ℕ) :=
  (range (m+1)).filter fun i => Box k n (2^i)

theorem initial (lo : 6 ≤ k) (hi : k ≤ 8) (hn : 2^m ≤ n)
    (ha : 3*a ≤ 2*m) (room : 16*2^a ≤ n^2) : (scales k n a).card = a+1 := by
  have eq : scales k n a = range (a+1) := by
    apply filter_true_of_mem
    intro i mem
    have small : i ≤ a := by simpa using mem
    apply narrow lo hi ((by positivity : 0 < 2^m).trans_le hn) (by positivity)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small)).trans room)
    apply le_trans _ (Nat.pow_le_pow_left hn 2)
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [eq,card_range]

theorem begin_bound (lo : 6 ≤ k) (hn : n ≤ 2^(m+1))
    (ha : a ≤ 2*m) (large : m ≤ 2*a+1)
    (rows : Fin (2^a) → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : localOrderAdmissible true k rows) :
    (∑ i, (rows i).length)^96 ≤ 2^(512+64*(m+a)) := by
  let M := ∑ i, (rows i).length
  have cube : M^3 ≤ 2^(16+2*(m+a)) := by
    rcases half_three_mass_cubic_or_linear rows ss (k:=k) ok (by omega) with h|h
    · let b := max m a
      have cap := Nat.pow_le_pow_right (by decide : 0<2) (by unfold b; omega : a ≤ b+1)
      have vn := hn.trans (Nat.pow_le_pow_right (by decide) (by unfold b; omega : m+1 ≤ b+1))
      have bd : M ≤ 2^(b+5) := by
        rw [show b+5=b+1+4 by omega,pow_add]
        change M ≤ 8*(n+2^a) at h
        omega
      apply (Nat.pow_le_pow_left bd 3).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold b;omega)
    apply h.trans
    apply (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right (2^a) hn) 2)).trans
    rw [← pow_add,← pow_mul,show (1024:ℕ)=2^10 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c := Nat.pow_le_pow_left cube 32
  rw [← pow_mul,← pow_mul] at c
  exact c.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem flat (small : 144*H ≤ 145*B) : H^96 ≤ 2*B^96 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (144:ℕ)^96)
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left small 96).trans
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem mark (ok : Box k n (2^(j+1))) :
    (scales k n (j+1)).card = (scales k n j).card+1 := by
  have fresh : j+1 ∉ scales k n j := by simp [scales]
  have add : scales k n (j+1) = insert (j+1) (scales k n j) := by
    unfold scales
    rw [range_add_one,filter_insert,ite_eq_left ok]
  rw [add,card_insert_of_notMem fresh]

end OnlineReachabilityPreservers.Strip
