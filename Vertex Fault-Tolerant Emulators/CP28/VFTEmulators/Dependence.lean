import VFTEmulators.OnlineScale
namespace VFTEmulators.Inter

/-- Common explicit k-dependence for the exact and efficient online results. -/
def growth (k : ℕ) := 2^(64*k*Nat.clog 2 (k+1))

def headline (n f k m : ℕ) :=
  m ≤ growth k*n*f ∨
    m^k ≤ (growth k*logN n^2)^k * n^(k+1)*f^(k/2)

theorem absorb_factor {k : ℕ} (pk : 0 < k) :
    4*factor k*(1073741824*k^4)*(2*k) ≤ growth k := by
  have h : factor k ≤ 2^17*k^3*(32*k)^(k-1) := by
    have t : 1 ≤ (32*k)^(k-1) := Nat.one_le_pow _ _ (by omega)
    have p : k^2 ≤ k^3 := Nat.pow_le_pow_right pk (by decide)
    have q : k ≤ k^3 := Nat.le_self_pow (by decide) _
    have r := Nat.mul_le_mul_left (k^3) t
    unfold factor
    nlinarith only [p,q,r]
  let u := k+1
  have a : 2 ≤ u := by unfold u;omega
  have b : k ≤ u := by unfold u;omega
  have c : 32*k ≤ u^6 := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left a 5) b
  calc
    _ ≤ 4*(2^17*k^3*(32*k)^(k-1))*(1073741824*k^4)*(2*k) := by gcongr
    _ = 2^50*k^8*(32*k)^(k-1) := by ring
    _ ≤ u^50*u^8*(u^6)^(k-1) := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left a _) (Nat.pow_le_pow_left b _)) (Nat.pow_le_pow_left c _)
    _ = u^(50+8+6*(k-1)) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ u^(64*k) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2^Nat.clog 2 (k+1))^(64*k) := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul,Nat.mul_comm, growth]

theorem to_headline {n f k m g : ℕ} (pk : 0 < k) (hg : g ≤ 2*k*f)
    (bound : Rate n g k m) : headline n f k m := by
  have cap := absorb_factor pk
  rcases bound with h|h
  · left
    have a : 0 < 1073741824*k^4 := by positivity
    have ab : 4*factor k*(2*k) ≤ growth k :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ a)).trans cap
    calc
      _ ≤ 4*factor k*n*(2*k*f) := h.trans (Nat.mul_le_mul_left _ hg)
      _ = 4*factor k*(2*k)*n*f := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ab)
  right
  rw [explicitScale] at h
  have gf : g^(k/2) ≤ (2*k)^k*f^(k/2) := by
    apply le_trans (Nat.pow_le_pow_left hg _)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ gf
    _ = (4*factor k*(1073741824*k^4)*(2*k)*logN n^2)^k*n^(k+1)*f^(k/2) := by
      simp only [mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ cap) _))

end VFTEmulators.Inter
