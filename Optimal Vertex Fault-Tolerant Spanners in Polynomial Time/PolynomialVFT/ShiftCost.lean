import PolynomialVFT.DistinctShift

namespace PolynomialVFT.Conditional

/-- The numerical descriptor uses natural residues in the same list order.
A digit costs a halving, a remainder, a test, an addition and a reduction,
with two more units for the list case and read. -/
def accumulate (q : ℕ) : List ℕ → ℕ → ℕ × ℕ
  | [], _ => (0,0)
  | a::w, x =>
    let z := accumulate q w (x/2)
    (((if x%2 = 0 then 0 else a) + z.1)%q,z.2+7)

def execute (q i : ℕ) (w : List ℕ) (x : ℕ) : ℕ × ℕ :=
  let z := accumulate q w (x/q)
  let y := (x%q + z.1)%q
  let t := q/2
  let j := y/t
  let a := if j = 0 then i%t else i/t%t
  (if j < 2 then j*t+(y%t+a)%t else y,z.2+16)

variable {q n u L k : ℕ}

def fields (w : Row q) := w.map ZMod.val

theorem acc_spec [NeZero q] (w : Row q) (b : ℕ) :
    accumulate q (fields w) b = ((bias w b).val,7*w.length) := by
  induction w generalizing b with
  | nil => simp [fields,accumulate,bias]
  | cons a w ih =>
    rw [bias,List.length_cons,mul_add,mul_one,show fields (a::w) = a.val::fields w by rfl,
      accumulate,ih,ZMod.val_add]
    split <;> simp

theorem program (d : Descriptor q) (hq : 2 ≤ q) (x : ℕ) :
    execute q d.position (fields d.shifts) x = ((evaluate d x).val,7*d.shifts.length+16) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero (q/2) := ⟨by omega⟩
  rw [execute,acc_spec,evaluate,tagged,Separate.rotate,ZMod.val_natCast_of_lt
    (Separate.bound_rotate (Nat.mul_div_le q 2) _ (ZMod.val_lt _))]
  unfold Separate.rotateRaw
  simp only [raw,ZMod.val_add,ZMod.val_natCast]
  split
  · simp only [stamp]
    split <;> simp [ZMod.val_natCast,mul_comm]
  · rfl

theorem score_le [NeZero q] (w : Row q) (t : Table) : (score w t).1 ≤ q*total t := by
  induction t with
  | nil => simp [score,total]
  | cons c t ih =>
    have hv : signal w c.x c.y ≤ q := by
      have := NeZero.pos q
      unfold signal
      split_ifs <;> omega
    rw [score,total,mul_add,mul_comm q c.mass]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) ih

theorem total_le [NeZero q] (hn : n ≤ q*2^L) (k u : ℕ) :
    total (train q n u L k).table ≤ (1+u)^k * n^2 := by
  have hq := NeZero.pos q
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^k by positivity)
  apply (invariant (q := q) u hn k).2.2.2.2.2.trans
  rw [← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left
    (by nlinarith only [Nat.le_mul_of_pos_left u hq]) _) (active_spec q n).2.1

/-- This bounds every candidate score for every stage, even on rows
other than the selected minimizers. R is the common input bit width. -/
theorem widths (hq : 1 < q) (hqn : q ≤ n) (hn : n ≤ q*2^L) {R : ℕ} (hr : n < 2^R)
    (hu : 1+u ≤ 2^R) (hk : k ≤ 12*q) (w : Row q) :
    let z := train q n u L k
    total z.table < 2^((12*q+3)*R) ∧
    (score w z.table).1 < 2^((12*q+3)*R) ∧
    ∀ c ∈ z.table, c.mass < 2^((12*q+3)*R) := by
  have : NeZero q := ⟨by omega⟩
  let t := (train q n u L k).table
  have h : q*total t < 2^((12*q+3)*R) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (total_le hn k u))
    have h1 := (Nat.pow_le_pow_left hu k).trans
      (Nat.pow_le_pow_right (show 0 < 2^R by positivity) hk)
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_le (hqn.trans_lt hr)
      (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hr.le 2)) (by positivity))
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    congr 1
    ring
  have ht := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (NeZero.pos q)) h
  exact ⟨ht,(score_le w t).trans_lt h,fun _ hc => (cell_le hc).trans_lt ht⟩

def budget (n q L : ℕ) := (1+12*q*(L*q+1))*n^2

theorem work (hq : 1 < q) (hn : n ≤ q*2^L) (u : ℕ) :
    (train q n u L (12*q)).visits ≤ budget n q L := by
  have : NeZero q := ⟨by omega⟩
  rw [(invariant (q := q) u hn (12*q)).2.2.2.2.1,budget,add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (active_spec q n).2.2.1) _

end PolynomialVFT.Conditional
