import PolynomialVFT.Quartet
namespace PolynomialVFT.Conditional
variable {q n u L j k : ℕ}
theorem prefix_widths {k : ℕ} (hq : 1 < q) (hqn : q ≤ n) (hn : n ≤ q*2^L) {R : ℕ} (hr : n < 2^R)
    (hu : 1+u ≤ 2^R) (hk : j ≤ k) (w : Row q) :
    let z := train q n u L j
    total z.table < 2^((k+3)*R) ∧
    (score w z.table).1 < 2^((k+3)*R) ∧
    ∀ c ∈ z.table, c.mass < 2^((k+3)*R) := by
  have : NeZero q := ⟨by omega⟩
  let t := (train q n u L j).table
  have h : q*total t < 2^((k+3)*R) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (total_le hn j u))
    have h1 := (Nat.pow_le_pow_left hu j).trans
      (Nat.pow_le_pow_right (show 0 < 2^R by positivity) hk)
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_le (hqn.trans_lt hr)
      (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hr.le 2)) (by positivity))
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 1
    ring
  have ht := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (NeZero.pos q)) h
  exact ⟨ht,(score_le w t).trans_lt h,fun _ hc => (cell_le hc).trans_lt ht⟩

/-- All counts and bit bounds refer to the same training run. -/
def Charged (q n D k : ℕ) :=
  let L := bits q n
  let z := train q n (D-1) L k
  let R := Nat.log 2 n + 1
  z.visits = n^2+k*(L*q+1)*(active q n).length ∧
  z.visits ≤ 3*n^6 ∧
  ∀ j, j ≤ k → ∀ w : Row q,
    let t := (train q n (D-1) L j).table
    total t < 2^((k+3)*R) ∧ (score w t).1 < 2^((k+3)*R) ∧
    ∀ c ∈ t, c.mass < 2^((k+3)*R)

theorem charged (hq : 2 ≤ q) (hn : q ≤ n) (hk : k ≤ (q/2)^2) :
    Charged q n (Nat.clog q n) k := by
  have : NeZero q := ⟨by omega⟩
  have hL := capacity_bits (by omega : 0 < q) n
  have hv := (invariant (q := q) (Nat.clog q n-1) hL k).2.2.2.2.1
  refine ⟨hv,?_,?_⟩
  · rw [hv]
    have hh : bits q n ≤ n := (few_bits q n).trans (Nat.log_lt_self 2 (by omega))
    have h1 : bits q n*q+1 ≤ 2*n^2 := by
      nlinarith only [Nat.mul_le_mul hh hn,show 1 ≤ n^2 from
        (show 1 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)]
    have h2 := hk.trans (Nat.pow_le_pow_left (by omega : q/2 ≤ n) 2)
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul h2 h1) (active_spec q n).2.2.1
    have h4 := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 6)
    nlinarith only [h3,h4]
  · have hr := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hd : Nat.clog q n ≤ Nat.log 2 n+1 :=
      Nat.clog_le_of_le_pow (hr.le.trans (Nat.pow_le_pow_left hq _))
    have hu : 1+(Nat.clog q n-1) ≤ 2^(Nat.log 2 n+1) := by
      have ht := Nat.lt_two_pow_self (n := Nat.log 2 n+1)
      omega
    exact fun _ hj w => prefix_widths hq hn hL hr hu hj w

end PolynomialVFT.Conditional
