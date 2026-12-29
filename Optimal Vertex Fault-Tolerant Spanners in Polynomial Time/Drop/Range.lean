import Drop.Family

namespace PolynomialVFT.Drop
open Generate.Field
variable {p r D d q n : ℕ}

/-- Degree for the wider domain, with space reserved for the low block. -/
def degree (r D : ℕ) := D - 1 - (D-2)/(2*(r+1))

theorem degree_bounds (hr : 0 < r) (hd : 4 ≤ D) :
    let k := degree r D
    1 ≤ k ∧ k ≤ D ∧ k ≤ 2*(r+1)*(D-k) ∧
    (2*r+1)*D ≤ 2*((r+1)*k+r) := by
  let t := (D-2)/(2*(r+1))
  have h1 : 2*(r+1)*t ≤ D-2 := Nat.mul_div_le _ _
  have h2 : D-2 < 2*(r+1)*(t+1) := Nat.lt_mul_div_succ (D-2) (by omega)
  have h3 : t ≤ D-2 := Nat.div_le_self _ _
  have hk : D = degree r D+t+1 := by unfold degree t; omega
  have hk2 : degree r D ≤ D-1 := Nat.sub_le _ _
  have h4 : D-degree r D = t+1 := by omega
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [h4]
    omega
  · nlinarith only [h1,Nat.mul_le_mul_left (2*(r+1)) hk.le,show D-2+2=D by omega]

theorem fit (hp : 2 ≤ p) (ht : 3*q ≤ 4*p^r)
    (hvol : (2*r+1)*D ≤ 2*((r+1)*d+r)) :
    q^D ≤ (p^(r+1))^d*p^r := by
  have h1 : q^2 ≤ p^(2*r+1) := by
    rw [pow_succ p,mul_comm 2 r,pow_mul]
    nlinarith only [Nat.pow_le_pow_left ht 2, Nat.mul_le_mul_left ((p^r)^2) hp,
      show 0 ≤ (p^r)^2 from Nat.zero_le _]
  have h2 : (q^2)^D ≤ p^(2*((r+1)*d+r)) := (Nat.pow_le_pow_left h1 D).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega : 0 < p) hvol)
  rw [← pow_mul,mul_comm 2 D,pow_mul q,mul_comm 2 ((r+1)*d+r),pow_mul p] at h2
  rw [← pow_mul,← pow_add]
  exact le_of_not_gt fun he => (Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)).not_ge h2

theorem choose_degree (hp : 2 ≤ p) (hr : 0 < r) (hd : 4 ≤ D)
    (hq : p^r ≤ q)
    (hw : (q-p^r)*(D-1) ≤ p^r ∨ (q-p^r)*(2*(r+1)) ≤ p^r) :
    ∃ d, 1 ≤ d ∧ d ≤ D ∧ q ≤ 2*p^r ∧ q^D ≤ (p^(r+1))^d*p^r ∧ q*d ≤ D*p^r := by
  have he : q = p^r+(q-p^r) := by omega
  rcases hw with hw|hw
  · have ht := (Nat.mul_le_mul_left (q-p^r) (by omega : 3 ≤ D-1)).trans hw
    refine ⟨D-1,by omega,by omega,by omega,fit hp (by omega) ?_,?_⟩
    · nlinarith only [Nat.mul_le_mul_left (2*(r+1)) (show D ≤ D-1+1 by omega),hd]
    · nlinarith only [hw,Nat.mul_le_mul_right (D-1) he.le,
        Nat.mul_le_mul_left (p^r) (show D-1+1 ≤ D by omega)]
  · have ht := (Nat.mul_le_mul_left (q-p^r) (by omega : 4 ≤ 2*(r+1))).trans hw
    obtain ⟨h1,h2,h3,h4⟩ := degree_bounds hr hd
    refine ⟨degree r D,h1,h2,by omega,fit hp (by omega) h4,?_⟩
    nlinarith only [Nat.mul_le_mul_left (q-p^r) h3,Nat.mul_le_mul_right (D-degree r D) hw,
      Nat.mul_le_mul_right (degree r D) he.le,
      Nat.mul_le_mul_left (p^r) (show degree r D+(D-degree r D) ≤ D by omega)]

theorem range_exact [Fact p.Prime] (hr : 0 < r) (hD : D = Nat.clog q n)
    (hd : 4 ≤ D) (hq : p^r ≤ q)
    (hw : (q-p^r)*(D-1) ≤ p^r ∨ (q-p^r)*(2*(r+1)) ≤ p^r) :
    ∃ d, 1 ≤ d ∧ d ≤ D ∧ ∃ T : Tensor (r+1), Meets p r q n D d T := by
  have hp := (Fact.out : p.Prime).two_le
  have hq' : 1 < q := (one_lt_pow₀ (by omega : 1 < p) hr.ne').trans_le hq
  have hn := (Nat.lt_clog_iff_pow_lt hq').mp (by omega : 3 < Nat.clog q n)
  obtain ⟨d,h1,h2,h3,h4,h5⟩ := choose_degree hp hr hd hq hw
  refine ⟨d,h1,h2,criterion hr h1 h2 hq h3
    ((Nat.le_self_pow (by decide : 3 ≠ 0) q).trans hn.le) ?_ ?_ h5⟩
  · rw [← pow_add]
    refine le_trans ?_ ((Nat.pow_le_pow_left hq 3).trans hn.le)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact (Nat.le_pow_clog hq' n).trans (by rwa [← hD])

end PolynomialVFT.Drop
