import BanksQueue
namespace DynamicSpanners.Regroup.Link.Cycle
open Plan
def radix (k n : ℕ) := 2^(n.log2/k+1)
def depth (n : ℕ) := 12*logWidth n
def trials (p n : ℕ) := (p+2)*logWidth n
def drawsAt (p n : ℕ) := (p+20)*logWidth n

theorem radius {n k : ℕ} (np : 0<n) (kp : 0<k) :
    0 < radix k n ∧ n ≤ radix k n ^ k ∧ radix k n ^ k ≤ 2^k*n := by
  unfold radix
  refine ⟨Nat.pow_pos (by decide),?_,?_⟩
  · rw [←Nat.pow_mul]
    apply Nat.lt_log2_self.le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.succ_mul,Nat.mul_comm (n.log2/k)]
    have := Nat.mod_add_div n.log2 k
    have := Nat.mod_lt n.log2 kp
    omega
  · rw [← Nat.pow_mul]
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.log2_self_le np.ne'))
    rw [← Nat.pow_add,Nat.succ_mul,Nat.add_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.div_mul_le_self ..) _)

theorem room {p n k j : ℕ} (large : 36*(p+256) ≤ n.log2)
    (kt : k=4 ∨ k=9) :
    let q := radix k n
    let h := radix j (drawsAt p n)
    2 ≤ n ∧ q ≤ n ∧ trials p n ≤ n ∧ h ≤ q ∧
      8192*depth n ≤ q^2 ∧ 256*depth n*h ≤ q := by
  intro q h
  let y := n.log2/36
  have yp : p+256 ≤ y := by unfold y;omega
  have y1 : 1 ≤ y := by omega
  have n2 : 2 ≤ n := by
    by_contra! hn
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> change 36*(p+256) ≤ 0 at large <;> omega
  have cap : q ≤ n := by
    apply le_trans _ (Nat.log2_self_le (by omega : n ≠ 0))
    exact Nat.pow_le_pow_right (by decide : 0<2)
      (show n.log2/k+1 ≤ n.log2 by rcases kt with rfl|rfl <;> omega)
  have high : y^8 ≤ q := by
    rw [show 8=2*4 by decide,Nat.pow_mul]
    apply (Nat.pow_le_pow_left (exp_sq (by omega : 4 ≤ y)) 4).trans
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0<2)
      (show y*4 ≤ n.log2/k+1 by unfold y;rcases kt with rfl|rfl <;> omega)
  have w : logWidth n ≤ 37*y := by unfold y logWidth;omega
  have xlim : drawsAt p n ≤ 37*y^2 :=
    (Nat.mul_le_mul (by omega : p+20 ≤ y) w).trans (le_of_eq (by ring))
  have x3 : 2*drawsAt p n ≤ y^3 := by
    apply (Nat.mul_le_mul_left 2 xlim).trans
    rw [←Nat.mul_assoc,show y^3=y*y^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : h ≤ y^3 := by
    have xp : 0 < drawsAt p n := Nat.mul_pos (by omega) (Nat.succ_pos _)
    apply le_trans _ x3
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.log2_self_le xp.ne'))
    rw [Nat.mul_comm 2,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ (Nat.div_le_self _ _))
  have sq := Nat.pow_le_pow_left (by omega : 256 ≤ y) 2
  have b3 : depth n ≤ y^3 := by
    have u := Nat.mul_le_mul_left 12 w
    rw [←Nat.mul_assoc] at u
    apply u.trans
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right y (by omega)
  have big : y^3 ≤ q := (Nat.pow_le_pow_right y1 (by decide : 3 ≤ 8)).trans high
  have r : trials p n ≤ drawsAt p n := Nat.mul_le_mul_right _ (by omega)
  refine ⟨n2,cap,(r.trans (by omega : drawsAt p n ≤ y^3)).trans (big.trans cap),
    h3.trans big,?_,?_⟩
  · apply (Nat.mul_le_mul (by omega : 8192 ≤ y^2) b3).trans
    rw [← Nat.pow_add]
    have lo : q ≤ q^2 := by
      have b := Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0<2) : 0 < q) (by decide : 1 ≤ 2)
      rw [Nat.pow_one] at b;exact b
    exact (Nat.pow_le_pow_right y1 (by decide : 2+3 ≤ 8)).trans (high.trans lo)
  · apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 256 ≤ y) b3) h3).trans
    rw [show y*y^3*y^3=y^7 by ring]
    exact (Nat.pow_le_pow_right y1 (by decide : 7 ≤ 8)).trans high
end DynamicSpanners.Regroup.Link.Cycle
