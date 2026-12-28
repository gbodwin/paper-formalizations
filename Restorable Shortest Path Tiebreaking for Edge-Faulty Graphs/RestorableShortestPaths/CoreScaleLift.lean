import RestorableShortestPaths.CoreNeighborhoods

/-!
# Substituting a center count into powered preserver bounds

For b in {1,2,8} the number of centers is at most a constant times
n^(1/(b+1)). Hence the excess rounds are of order n^(b/(b+1)) times
polylogarithms, and the preserver uses O(n^(2−1/(b+1))) edges.
-/

namespace RestorableShortestPaths.Distributed.Additive

open Truncated Sample

variable {n b c f K M : Nat}

def factor (b c K : Nat) := K * 2^b * coeff b c
def budget (b c f K : Nat) := factor b c K + coeff b c + 2*(f+1)^2 + 1

theorem quota_power (hn : 2 ≤ n) (hb : 0 < b) (c : Nat) :
    n^(b-1)*quota n b c ≤ (coeff b c)^b*((scale n b)^b)^b := by
  let r := scale n b
  have h₁ : n^(b-1) ≤ (r^(b+1))^(b-1) := Nat.pow_le_pow_left (scale_bound hn b) _
  have h₂ : quota n b c ≤ (coeff b c)^b*r :=
    (quota_bound hn b c).2.2.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow hb.ne' _))
  have he : (b+1)*(b-1)+1 = b*b := by
    cases b with
    | zero => contradiction
    | succ b => simp only [Nat.add_sub_cancel];ring
  apply (Nat.mul_le_mul h₁ h₂).trans
  change _ ≤ (coeff b c)^b*(r^b)^b
  rw [← Nat.pow_mul,← Nat.pow_mul,← he,Nat.pow_succ]
  exact le_of_eq (by ac_rfl)

theorem duration (hn : 2 ≤ n) (hb : 0 < b)
    (hm : M^b ≤ (K*2^b)^b*n^(b-1)*quota n b c) :
    M ≤ factor b c K * (scale n b)^b := by
  rw [← Nat.pow_le_pow_iff_left hb.ne']
  rw [Nat.mul_assoc] at hm
  apply hm.trans
  apply (Nat.mul_le_mul_left _ (quota_power hn hb c)).trans
  rw [factor,Nat.mul_pow (K*2^b*coeff b c),Nat.mul_pow (K*2^b),Nat.mul_assoc]

theorem preserver_edges (hn : 2 ≤ n) (hb : 0 < b)
    (hm : M^b ≤ (K*2^b)^b*n^(2*b-1)*quota n b c) :
    M ≤ factor b c K * (scale n b)^b * n := by
  rw [← Nat.pow_le_pow_iff_left hb.ne']
  rw [show 2*b-1 = (b-1)+b by omega,Nat.pow_add] at hm
  apply hm.trans
  calc
    _ = (K*2^b)^b * (n^(b-1)*quota n b c)*n^b := by ring
    _ ≤ (K*2^b)^b * ((coeff b c)^b*((scale n b)^b)^b)*n^b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (quota_power hn hb c))
    _ = _ := by
      rw [factor,Nat.mul_pow _ n,Nat.mul_pow _ ((scale n b)^b),Nat.mul_pow (K*2^b)]
      ac_rfl

theorem quota_sharp (hn : 2 ≤ n) (hb : 0 < b) (c : Nat) :
    quota n b c ≤ coeff b c * (scale n b)^b :=
  (quota_bound hn b c).2.2.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow hb.ne' _))

theorem attached_edges (hn : 2 ≤ n) (hb : 0 < b) (c f K : Nat) :
    factor b c K * (scale n b)^b * n +
      n*((f+1)*(rate n b*coverLog n c)+quota n b c*coverLog n c) ≤
        (budget b c f K * coverLog n c) * units 1 (b+1) (scale n b) * n := by
  let r := scale n b
  let k := coverLog n c
  have h₁ := Nat.le_mul_of_pos_right (factor b c K * r^b * n) (coverLog_pos n c)
  have h₂ := Nat.mul_le_mul_left (f+1) (Nat.mul_le_mul_right k (rate_bound hn b).2.2)
  have h₃ := Nat.mul_le_mul_right k (quota_sharp hn hb c)
  have h₄ : factor b c K + coeff b c + 2*(f+1) ≤ budget b c f K := by
    unfold budget
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (f+1)
    omega
  apply (Nat.add_le_add h₁ (Nat.mul_le_mul_left n (Nat.add_le_add h₂ h₃))).trans
  rw [units,Nat.add_sub_cancel,Nat.one_mul]
  apply Nat.le_trans _ (Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k h₄)))
  unfold r k
  exact le_of_eq (by ring)

end RestorableShortestPaths.Distributed.Additive
