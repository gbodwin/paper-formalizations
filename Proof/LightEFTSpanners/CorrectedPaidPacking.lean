import LightEFTSpanners.CorrectedPaidProjection

/-! Assemble the measured production of the edge lists. Prices are
in the binary RAM of CorrectedBinaryArithmetic. A scalar slot pays
operand reads, control and writes including table addresses. -/
namespace LightEFTSpanners.Pack.Meter
open Finset Raw
variable {n m k q : ℕ}

def slotBound (n m k : ℕ) :=
  tablePass n m k + descentFee n m k m + emitFee n m k

set_option maxHeartbeats 2000000 in
theorem descent_mono {a b u v : ℕ} (h : a ≤ b) (hc : u ≤ v) :
    descentFee n a u a ≤ descentFee n b v b := by
  unfold descentFee layer reductionFee paintSlots rootFee splitFee tripleFee allFee pairFee
    roundSlots exchangeSlots scanSlots tablePass tableSlots limit querySlots networkSlots
  dsimp only
  gcongr

theorem slot_mono {a b u v : ℕ} (h : a ≤ b) (hc : u ≤ v) :
    slotBound n a u ≤ slotBound n b v := by
  unfold slotBound
  refine Nat.add_le_add (Nat.add_le_add ?_ (descent_mono h hc)) ?_
  · unfold tablePass tableSlots
    gcongr
  · unfold emitFee forestFee pruneFee querySlots networkSlots tablePass tableSlots
    gcongr

def arena (n m : ℕ) := slotBound n (2*m) n + 8*(n+m+1)
def word (n m : ℕ) := (arena n m).log2+2
/-- Pay a padded scan of the arena for indirect operand access as
well as arithmetic. Endpoint and color lookups may use linear lists. -/
def price (n m : ℕ) := (arena n m + 1) * Binary.heavy (word n m)
def budget (n m : ℕ) := slotBound n (2*m) n * price n m

theorem fits (n m : ℕ) : arena n m < 2^(word n m) :=
  (Nat.lt_log2_self (n:=arena n m)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold word; omega))

theorem packing_registers (n m : ℕ) :
    slotBound n (2*m) n < 2^(word n m) ∧
      2*(2*m) + n + 2*n + 2*m + 1 < 2^(word n m) := by
  have hh := fits n m
  unfold arena at hh
  omega

/-- The costed allocator sees two tags per retained row. Copies of
the full list, masks and color output use the original row bound.
The executable never needs to compute an optimum for this stage. -/
def packed (xs : List (Row n)) (Z : Finset (Key n)) (q : ℕ) :=
  let ks := (restrictRows xs Z).map Row.key
  let es := duplicated ks
  let m := 2*xs.length
  let z := walk es (q+1) es.length (freeze es copies) es.toFinset
  let y := emit ks (read z.1) m
  (y.1,(tablePass n m (q+1)+z.2+y.2)*price n xs.length)

theorem packed_spec (xs : List (Row n)) (Z : Finset (Key n)) (hq : q+1 ≤ n) :
    read (packed xs Z q).1 = produce xs Z q ∧
      (packed xs Z q).2 ≤ budget n xs.length := by
  let ks := (restrictRows xs Z).map Row.key
  let es := duplicated ks
  let m := 2*xs.length
  have hk : ks.length ≤ xs.length := by
    unfold ks
    rw [List.length_map]
    exact List.length_filter_le ..
  have hl : es.length ≤ m := by
    rw [show es = duplicated ks from rfl,copies_length]
    exact Nat.mul_le_mul_left _ hk
  have hh : ks.length ≤ m := by unfold m; omega
  obtain ⟨he,hb⟩ := walk_spec (Nat.succ_pos q) (copies_even ks)
    (es:=es) (fun e h => List.mem_toFinset.mp h) es.length
  let z := walk es (q+1) es.length (freeze es copies) es.toFinset
  obtain ⟨hy,hc⟩ := emit_spec (read z.1) hh
  constructor
  · change read (emit ks (read z.1) m).1 = _
    rw [hy]
    have hz : z.1 = descend es (q+1) es.length (freeze es copies) es.toFinset := he
    rw [hz]
    rfl
  · have hcost : tablePass n m (q+1) + z.2 + (emit ks (read z.1) m).2 ≤
        slotBound n m (q+1) :=
      Nat.add_le_add (Nat.add_le_add_left (hb.trans (descent_mono hl le_rfl)) _) hc
    exact Nat.mul_le_mul_right _ (hcost.trans (slot_mono le_rfl hq))

end LightEFTSpanners.Pack.Meter
