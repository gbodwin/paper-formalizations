import RoundBase
namespace BH.Source
open Finset
open Classical
def ShiftSupply (n p T : ℕ) :=
  ∃ H b : ℕ, 2 ≤ H ∧ p*T*H^2 ≤ n^2 ∧ n^2 ≤ 4194304*p*T*H^2 ∧
    b*n ≤ 16384*H*p ∧ GridFamily n p H b false

theorem appendix_grid (n p T : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (log : Real.log n ≤ T) (enough : T^3 ≤ p) (fits : 8192*p ≤ n) :
    ShiftSupply n p T := by
  obtain ⟨q,hq,lo,hi⟩ := ceiling_pow p (T^3) 2 (by decide) (Nat.pow_pos ht) enough
  let L := 16*q*T
  let M := 128*q*T^2
  let C := 2*T
  let b := C*q+1-q
  have hl : 2 ≤ L := by
    unfold L
    exact (show 2 ≤ 16*q by omega).trans (Nat.le_mul_of_pos_right _ ht)
  have ub : L*M ≤ 8192*p := by
    unfold L M
    linarith only [hi]
  have lm : p ≤ L*M := by
    unfold L M
    linarith only [lo,Nat.zero_le p]
  have fit : L*M ≤ n := ub.trans fits
  have pos : 0 < L*M := hp.trans lm
  obtain ⟨K,len,high⟩ := copies pos fit
  have cap : 4*L*C ≤ M := by unfold L C M;exact le_of_eq (by ring)
  have lower : T*q ≤ b := by
    unfold b C;rw [mul_assoc];have := Nat.le_mul_of_pos_left q ht;omega
  have upper : b ≤ L := by
    unfold b L C;rw [mul_assoc,mul_comm T q,mul_assoc];omega
  have half : M/2 = 64*q*T^2 := by
    unfold M;rw [show 128*q*T^2=2*(64*q*T^2) by ring,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have count : p ≤ b*(M/2) := by
    rw [half]
    apply le_trans _ (Nat.mul_le_mul_right _ lower)
    linarith only [lo,Nat.zero_le p]
  have limit : b*(M/2) ≤ n^2 := by
    apply (Nat.mul_le_mul upper (Nat.div_le_self M 2)).trans
    exact fit.trans (by rw [sq];exact Nat.le_mul_of_pos_right n (by omega))
  have grid := weighted_base L M C q n p hn hp hq hl cap count (log_scale log) K len
    (Or.inr upper) limit
  let H := (K+1)*L
  have hpow : p*T ≤ M^2 := by
    unfold M
    linarith only [Nat.mul_le_mul_right T lo.le,Nat.zero_le (p*T)]
  have hpow' : M^2 ≤ 65536*p*T := by
    unfold M
    linarith only [Nat.mul_le_mul_right T hi]
  refine ⟨H,b,hl.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)),?_,?_,?_,grid⟩
  · have r := Nat.pow_le_pow_left len 2
    change (H*M)^2 ≤ n^2 at r
    rw [mul_pow,mul_comm] at r
    exact (Nat.mul_le_mul_right _ hpow).trans r
  · change n < 2*H*M at high
    linarith only [Nat.pow_le_pow_left high.le 2,Nat.mul_le_mul_right (H^2) hpow',
      Nat.zero_le (p*T*H^2)]
  have bM := (Nat.mul_le_mul_right M upper).trans ub
  change n < 2*H*M at high
  linarith only [Nat.mul_le_mul_left b high.le,Nat.mul_le_mul_left H bM]

end BH.Source
