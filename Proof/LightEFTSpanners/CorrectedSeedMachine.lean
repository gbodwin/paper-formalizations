import LightEFTSpanners.CorrectedSmallSeed

/-! A binary tariff on the actual seed computation. A scalar slot
includes a full padded arena scan for indirect operand fetch.
Proof witnesses and work counters do not occupy algorithm registers. -/
namespace LightEFTSpanners.SeedMatrix.Meter
open Raw Raw.Binary
variable {n m b q : ℕ} {xs : List (Row n)}

def arena (n m b : ℕ) := total n m b + 16*(n+m+b+dim n+count n+1)
def word (n m b : ℕ) :=
  (arena n m b).log2 + 2 + b + initial n m b +
    StrictLP.Meter.registers (dim n) (count n) (heightBits n m b)
def price (n m b : ℕ) := (arena n m b + 1) * heavy (word n m b)
def budget (n m b : ℕ) := total n m b * price n m b

theorem address_fit (n m b : ℕ) : arena n m b < 2^word n m b := by
  apply Nat.lt_log2_self.trans_le
  exact Nat.pow_le_pow_right (by decide) (by unfold word; omega)

theorem seed_width (n m b : ℕ) :
    total n m b < 2^word n m b ∧
    2^(SeedBudget.digitsBound m b) < 2^word n m b ∧
    StrictLP.Meter.registers (dim n) (count n) (heightBits n m b) ≤ word n m b := by
  refine ⟨(Nat.le_add_right _ _).trans_lt (address_fit n m b),
    pow_lt_pow_right₀ (by decide) ?_,by unfold word; omega⟩
  unfold word initial
  omega

def machine (n : ℕ) : SeedMachine n := fun xs q =>
  let p := price n xs.length (rowBits xs)
  if xs.length ≤ q+1 then ((keys xs,0),records n xs.length * p)
  else
    let y := generatePaid xs q
    (y.1,y.2 * p)

def quota (n : ℕ) (xs : List (Row n)) (_ : ℕ) := budget n xs.length (rowBits xs)

theorem machine_spec (hv : Valid xs) (hq : q+1 ≤ n) :
    (machine n xs q).1 = compute xs q ∧
    (machine n xs q).2 ≤ quota n xs q ∧ ValidRegisters xs q (rowBits xs) := by
  have hb := rows_fit (xs:=xs) le_rfl
  obtain ⟨he,hc⟩ := generate_spec hv hb hq
  simp only [machine]
  split
  · rename_i hm
    have ht : records n xs.length ≤ total n xs.length (rowBits xs) := by
      unfold total; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact ⟨(small_compute hv hm).symm,Nat.mul_le_mul_right _ ht,safe_all hv hb hq⟩
  · exact ⟨he,Nat.mul_le_mul_right _ hc,safe_all hv hb hq⟩

theorem machine_correct (n : ℕ) : GivenSeed (machine n) (quota n) := by
  intro xs hv q hq
  obtain ⟨he,hc,_⟩ := machine_spec (q:=q) hv (by omega)
  rw [he]
  exact ⟨compute_spec hv q,hc⟩

end LightEFTSpanners.SeedMatrix.Meter
