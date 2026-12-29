import PolynomialVFT.ChooseSize
namespace PolynomialVFT.Conditional
variable {q n k a : ℕ}

def SwapCharges (q n D k : ℕ) :=
  let L := bits q n
  let z := train q n (D-1) L k
  let R := Nat.log 2 n + 1
  z.visits = n^2+k*(L*q+1)*(active q n).length ∧
  z.visits ≤ 17*n^6 ∧
  ∀ j, j ≤ k → ∀ w : Row q,
    let t := (train q n (D-1) L j).table
    total t < 2^((k+3)*R) ∧ (score w t).1 < 2^((k+3)*R) ∧
    ∀ c ∈ t, c.mass < 2^((k+3)*R)

theorem swap_charges (hq : 2 ≤ q) (hn : q ≤ n) (hk : k ≤ 8*Nat.clog 2 q*q) :
    SwapCharges q n (Nat.clog q n) k := by
  have : NeZero q := ⟨by omega⟩
  have hL := capacity_bits (by omega : 0 < q) n
  have hv := (invariant (q := q) (Nat.clog q n-1) hL k).2.2.2.2.1
  refine ⟨hv,?_,?_⟩
  · rw [hv]
    have hh : bits q n ≤ n := (few_bits q n).trans (Nat.log_lt_self 2 (by omega))
    have h1 : bits q n*q+1 ≤ 2*n^2 := by
      nlinarith only [Nat.mul_le_mul hh hn,show 1 ≤ n^2 from
        (show 1 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)]
    have hq2 : Nat.clog 2 q ≤ n := Nat.clog_le_of_le_pow (hn.trans Nat.lt_two_pow_self.le)
    have h2 := hk.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hq2) hn)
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

def SwapGuarantee (q n a : ℕ) :=
  let c := 4*a
  let P := packets q n c
  Decoded q n (c*q) (bits q n) (c*Nat.clog q n+1) P ∧
  0 < P.length ∧
  (∀ x y : Fin n, x ≠ y →
    q*count (fun i : Fin P.length =>
      (decode q P[i] x.val).1 = (decode q P[i] y.val).1) ≤ Nat.clog q n*P.length) ∧
  SwapCharges q n (Nat.clog q n) (c*q)

theorem swaps_test (hq : 5 ≤ q) (hn : q ≤ n) (ha : 1 ≤ a)
    (hc : a ≤ 2*Nat.clog 2 q)
    (he : passes q n (Nat.clog q n-1) (4*a*q) (4*a*Nat.clog q n+1)) : SwapGuarantee q n a := by
  have hk : 4*a*q ≤ 8*Nat.clog 2 q*q := Nat.mul_le_mul_right _ (by omega)
  have hh := relabel hq hn (capacity_bits (by omega) n) (hk.trans (log_room hq)) (by omega) he
  have hl : (packets q n (4*a)).length = 4*a*q := hh.1
  refine ⟨hh,by rw [hl]; positivity,?_,swap_charges (by omega) hn hk⟩
  intro x y hxy
  exact (Nat.mul_le_mul_left q (Nat.le_of_lt_succ (hh.2.2.2.1 x y hxy))).trans
    (by rw [hl]; exact le_of_eq (by ring))

theorem swaps (hq : 5 ≤ q) (hn : q ≤ n) (ha : 1 ≤ a)
    (hc : a ≤ 2*Nat.clog 2 q) (he : eligible q n a) : SwapGuarantee q n a :=
  swaps_test hq hn ha hc (eligible_pass hq hn he)

theorem swaps_twelve (hq : 5 ≤ q) (hn : q ≤ n)
    (hs : (5 ≤ Nat.clog q n ∧ q ≤ (Nat.clog q n)^3) ∨
          (2 ≤ Nat.clog q n ∧ 55^3*q^2 ≤ (Nat.clog q n)^12) ∨ eligible q n 3) :
    SwapGuarantee q n 3 := by
  have hr : 1 < Nat.clog 2 q := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  apply swaps hq hn (by decide) (by omega)
  have hv := Nat.le_pow_clog (by omega : 1 < q) n
  rcases hs with ⟨hd,hs⟩|⟨_,hs⟩|hs
  · exact Or.inr (scalable hd hs hv)
  · exact Or.inr (threshold hs hv)
  · exact hs

def prepare (q n : ℕ) := packets q n (4*pick q n)

theorem automatic (hq : 5 ≤ q) (hn : q ≤ n) :
    SwapGuarantee q n (pick q n) ∧
    (prepare q n).length ≤ 8*Nat.clog 2 q*q ∧
    (∀ a, 1 ≤ a → eligible q n a → (prepare q n).length ≤ 4*a*q) ∧
    (∀ a, 1 ≤ a → q ≤ (Nat.clog q n)^a → (prepare q n).length ≤ 16*a*q) ∧
    (5 ≤ Nat.clog q n → ∀ a, 1 ≤ a → q ≤ (Nat.clog q n)^a →
      (prepare q n).length ≤ 4*a*q) := by
  obtain ⟨ha,hc,he,hm⟩ := pick_spec hq hn
  have hg := swaps hq hn ha hc he
  have hl : (prepare q n).length = 4*pick q n*q := hg.1.1
  rw [hl]
  refine ⟨hg,Nat.mul_le_mul_right _ (by omega),?_,?_,?_⟩
  · exact fun a h h' => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hm a h h'))
  · intro a h h'
    have := all_powers hq hn h h'
    exact Nat.mul_le_mul_right _ (by omega)
  · exact fun hd _ h h' => Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (coefficient hq hn h hd h'))

end PolynomialVFT.Conditional
