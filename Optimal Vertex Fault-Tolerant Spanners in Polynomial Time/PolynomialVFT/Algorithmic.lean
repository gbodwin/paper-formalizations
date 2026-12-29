import PolynomialVFT.ShiftCost
namespace PolynomialVFT.Conditional
open Finset
variable {q n u L k D b : ℕ}

/-- The least number of digits needed to encode all quotient blocks. -/
def bits (q n : ℕ) := Nat.clog 2 ((n-1)/q+1)

theorem capacity_bits (hq : 0 < q) (n : ℕ) : n ≤ q*2^bits q n := by
  have hd := Nat.lt_mul_div_succ (n-1) hq
  exact le_trans (by omega : n ≤ q*((n-1)/q+1))
    (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem few_bits (q n : ℕ) : bits q n ≤ Nat.log 2 n+1 := by
  apply Nat.clog_le_of_le_pow
  exact (Nat.succ_le_succ ((Nat.div_le_self (n-1) q).trans (Nat.sub_le _ _))).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

theorem room (hq : 64 ≤ q) : 12*q ≤ (q/2)^2 := by
  nlinarith [show 32 ≤ q/2 by omega,show q ≤ 2*(q/2)+1 by omega]

/-- An executable finite test also covers smaller parameters. The same
batch supplies every output and every charge in the conclusion. -/
theorem certified (hq : 2 ≤ q) (hn : q ≤ n) (hl : n ≤ q*2^L)
    (hk : k ≤ (q/2)^2) (hb : 0 < b) (ht : passes q n u k b) :
    let z := train q n u L k
    let h := family (n := n) (k := k) z
    Function.Injective h ∧
    (∀ x y, x ≠ y → count (fun i => h i x = h i y) < b) ∧
    (∀ i y, count (fun x => h i x = y) ≤ (n-1)/q+1) ∧
    z.visits = n^2+k*(L*q+1)*(active q n).length ∧
    z.rows.length = k ∧
    ∀ i : Fin k, let w := fields (row z i.val)
      w.length = L ∧ (∀ a ∈ w, a < q) ∧
      ∀ x : Fin n, execute q i.val w x.val = ((h i x).val,7*L+16) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨_,_,hr,_,hv,_⟩ := invariant (q := q) u hl k
  refine ⟨distinct_rows (by omega) hn hk _,enough (by omega) hl hb ht,
    buckets (by omega) _,hv,hr,?_⟩
  intro i
  have hh := at_row (q := q) u hl k i
  refine ⟨by simp [fields,hh],?_,?_⟩
  · intro a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact z.val_lt
  · intro x
    have h := program (read (train q n u L k) i.val) hq x.val
    simp only [read,hh] at h
    exact h

def construct (q n D : ℕ) := train q n (D-1) (bits q n) (12*q)

/-- Deterministic version of the 12q selection result. No prime premise,
field hypothesis, list certificate or oracle is supplied by the caller. -/
theorem deterministic (hq : 64 ≤ q) (hn : q ≤ n) (hd : 16 ≤ D)
    (hs : q ≤ D^3) (hvol : n ≤ q^D) :
    let z := construct q n D
    let h := family (n := n) (k := 12*q) z
    Function.Injective h ∧
    (∀ x y, x ≠ y → q*count (fun i => h i x = h i y) ≤ D*(12*q)) ∧
    (∀ i y, count (fun x => h i x = y) ≤ (n-1)/q+1) ∧
    z.visits ≤ budget n q (bits q n) ∧ z.rows.length = 12*q ∧
    ∀ i : Fin (12*q), let w := fields (row z i.val)
      w.length = bits q n ∧ (∀ a ∈ w, a < q) ∧
      ∀ x : Fin n, execute q i.val w x.val = ((h i x).val,7*bits q n+16) := by
  have hl := capacity_bits (by omega : 0 < q) n
  obtain ⟨hi,hc,hb,_,hr,he⟩ := certified (by omega) hn hl (room hq)
    (by omega) (capacity (by omega) hd hs hvol)
  refine ⟨hi,?_,hb,work (by omega) hl _,hr,he⟩
  intro x y hxy
  exact (Nat.mul_le_mul_left q (Nat.le_of_lt_succ (hc x y hxy))).trans (le_of_eq (by ring))

theorem literal (hq : 64 ≤ q) (hn : q ≤ n) (hd : 16 ≤ Nat.clog q n)
    (hs : q ≤ (Nat.clog q n)^3) :
    let D := Nat.clog q n
    let z := construct q n D
    let h := family (n := n) (k := 12*q) z
    Function.Injective h ∧
    (∀ x y, x ≠ y → q*count (fun i => h i x = h i y) ≤ D*(12*q)) ∧
    (∀ i y, count (fun x => h i x = y) ≤ (n-1)/q+1) ∧
    z.visits ≤ budget n q (Nat.log 2 n+1) ∧
    (∀ i : Fin (12*q), let w := fields (row z i.val)
      w.length = bits q n ∧ (∀ a ∈ w, a < q) ∧
      ∀ x : Fin n, execute q i.val w x.val = ((h i x).val,7*bits q n+16)) ∧
    ∀ j, j ≤ 12*q → ∀ w : Row q,
      let a := train q n (D-1) (bits q n) j
      total a.table < 2^((12*q+3)*(Nat.log 2 n+1)) ∧
      (score w a.table).1 < 2^((12*q+3)*(Nat.log 2 n+1)) ∧
      ∀ c ∈ a.table, c.mass < 2^((12*q+3)*(Nat.log 2 n+1)) := by
  obtain ⟨hi,hc,hb,hv,_,he⟩ := deterministic hq hn hd hs (Nat.le_pow_clog (by omega) _)
  refine ⟨hi,hc,hb,hv.trans ?_,he,?_⟩
  · unfold budget
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (few_bits q n)) _)) _)
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hD : Nat.clog q n ≤ Nat.log 2 n+1 :=
      Nat.clog_le_of_le_pow (hlt.le.trans (Nat.pow_le_pow_left (by omega) _))
    have hu : 1+(Nat.clog q n-1) ≤ 2^(Nat.log 2 n+1) := by
      have ht := Nat.lt_two_pow_self (n := Nat.log 2 n+1)
      omega
    exact fun _ hj w => widths (by omega) hn (capacity_bits (by omega) n) hlt hu hj w

end PolynomialVFT.Conditional
