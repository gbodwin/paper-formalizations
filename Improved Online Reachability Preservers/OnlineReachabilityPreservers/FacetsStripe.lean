import OnlineReachabilityPreservers.PrismLiteral

/-! Cover a field construction from the side with a prescribed root.
The other side can cost an unbounded number of strips. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Facets
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M r s t : ℕ}

def Grid (N P E : ℕ) : Prop :=
  ∃ rows : Fin P → List (Fin N), (∀ i, (rows i).Nodup) ∧
    BridgeFree (Before rows) 3 ∧ (∑ i, (rows i).length) = E

theorem stripe (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M)
    (pr : 0 < r) (aspect : p^r ≤ n^s)
    (model : ∀ q : ℕ, Nat.Prime q → Grid (q^r) (q^s) (q^s*q^t)) :
    p^r*n^t ≤ (2^(r+1)*M)^r := by
  obtain ⟨q,pq,lo,hi⟩ := prime_above_root pr hn
  have wide : p ≤ q^s := by
    apply (Nat.pow_le_pow_iff_left pr.ne').mp
    rw [← pow_mul,mul_comm s, pow_mul]
    exact aspect.trans (Nat.pow_le_pow_left lo _)
  obtain ⟨rows,ss,free,mass⟩ := model q pq
  have cover : q^s ≤ (q^s/p+1)*p := ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le
  have cap := scaled_rectangle_mass_bound (half := false) (k := 3)
    (by positivity : 0 < 2^r) (Nat.succ_pos _) top hi cover rows ss free
  rw [mass] at cap
  have step : p*q^t ≤ 2^(r+1)*M := by
    apply Nat.le_of_mul_le_mul_left _ (hp.trans_le wide)
    calc
      _ = q^s*q^t*p := by ring
      _ ≤ (q^s/p+1)*2^r*M*p := Nat.mul_le_mul_right _ cap
      _ = ((q^s/p+1)*p)*2^r*M := by ring
      _ ≤ (2*q^s)*2^r*M := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        rw [add_mul,one_mul]
        have := Nat.div_mul_le_self (q^s) p
        omega
      _ = _ := by ring
  refine (Nat.mul_le_mul_left (p^r) (Nat.pow_le_pow_left lo t)).trans ?_
  rw [← pow_mul,mul_comm r t,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left step _

theorem transpose_stripe (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling p n M)
    (pr : 0 < r) (aspect : p^r ≤ n^s)
    (model : ∀ q : ℕ, Nat.Prime q → Grid (q^s) (q^r) (q^s*q^t)) :
    p^r*n^t ≤ (2^(r+1)*M)^r := by
  obtain ⟨q,pq,lo,hi⟩ := prime_above_root pr hn
  have wide : p ≤ q^s := by
    apply (Nat.pow_le_pow_iff_left pr.ne').mp
    rw [← pow_mul,mul_comm s, pow_mul]
    exact aspect.trans (Nat.pow_le_pow_left lo _)
  obtain ⟨rows,ss,free,mass⟩ := model q pq
  have cover : q^s ≤ (q^s/p+1)*p := ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le
  have cap := scaled_rectangle_mass_bound (half := false) (k := 3)
    (Nat.succ_pos _) (by positivity : 0 < 2^r) top cover hi rows ss free
  rw [mass,mul_comm (2^r)] at cap
  have step : p*q^t ≤ 2^(r+1)*M := by
    apply Nat.le_of_mul_le_mul_left _ (hp.trans_le wide)
    calc
      _ = q^s*q^t*p := by ring
      _ ≤ (q^s/p+1)*2^r*M*p := Nat.mul_le_mul_right _ cap
      _ = ((q^s/p+1)*p)*2^r*M := by ring
      _ ≤ (2*q^s)*2^r*M := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        rw [add_mul,one_mul]
        have := Nat.div_mul_le_self (q^s) p
        omega
      _ = _ := by ring
  refine (Nat.mul_le_mul_left (p^r) (Nat.pow_le_pow_left lo t)).trans ?_
  rw [← pow_mul,mul_comm r t,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left step _

end OnlineReachabilityPreservers.Facets
