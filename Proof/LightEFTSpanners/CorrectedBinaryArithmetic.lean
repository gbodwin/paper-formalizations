import LightEFTSpanners.CorrectedEuclideanCost

/-! Rational addition and multiplication on numerator/denominator
records with a division counter. A charged machine instruction includes
an allowance for operand fetch, writes and control. The arithmetic fees
are model definitions, independent of the Lean compiler's implementation. -/
namespace LightEFTSpanners.Raw.Binary

abbrev Fraction := ℤ × ℕ

def encode (x : ℚ) : Fraction := (x.num,x.den)

def normalize (u : ℕ) (z : ℤ) (d : ℕ) : Fraction × ℕ :=
  let r := euclid (2*u) z.natAbs d
  ((z/(r.1:ℤ),d/r.1),r.2+2)

def scratch (W : ℕ) := W+W+1

def plus (W : ℕ) (x y : Fraction) :=
  normalize (scratch W) (x.1*y.2 + y.1*x.2) (x.2*y.2)

def times (W : ℕ) (x y : Fraction) :=
  normalize (scratch W) (x.1*y.1) (x.2*y.2)

def compareLE (x y : Fraction) := decide (x.1*y.2 ≤ y.1*x.2)

/-- One instruction with bounded word operands. The bit magnitude width
u includes all temporary products. The price covers 16 words of data and
control movement, plus a quadratic fee for multiplication or division. -/
def move (u : ℕ) := 16*(u+2)
def heavy (u : ℕ) := move u + (u+2)^2

/-- Padded rational fee. Reserve three products, one sum, two exact
quotients, and test, division and loop control for each Euclidean step. -/
def arithmeticFee (W : ℕ) :=
  let u := scratch W
  (3+1+2+3*(2*u)+1)*heavy u

def charged (W divisions : ℕ) :=
  (3+1+2+3*(divisions-2)+1)*heavy (scratch W)

theorem charged_le {W d : ℕ} (h : d ≤ 2*scratch W + 2) :
    charged W d ≤ arithmeticFee W :=
  Nat.mul_le_mul_right _ (by omega)

theorem normalize_spec {u : ℕ} {z : ℤ} {d : ℕ} (hz : z.natAbs < 2^u) (hd : d < 2^u) :
    let r := normalize u z d
    let g := z.natAbs.gcd d
    r.1 = (z/(g:ℤ),d/g) ∧ r.2 ≤ 2*u+2 ∧ Bounded u z.natAbs d (r.2-2) := by
  obtain ⟨hg,hc,ht⟩ := euclid_bound u u _ _ le_rfl hz hd
  simp only [normalize,hg,Nat.add_sub_cancel]
  exact ⟨trivial,Nat.add_le_add_right hc _,ht⟩

variable {W : ℕ} {x y : ℚ}
theorem product_bound {a b : ℕ} (ha : a < 2^W) (hb : b < 2^W) :
    a*b < 2^scratch W := by
  rw [scratch,pow_succ,pow_add]
  exact (Nat.mul_lt_mul_of_lt_of_lt ha hb).trans_le (Nat.le_mul_of_pos_right _ (by decide))

theorem plus_spec (hx : Fits W x) (hy : Fits W y) :
    let r := plus W (encode x) (encode y)
    r.1 = encode (x+y) ∧ charged W r.2 ≤ arithmeticFee W := by
  obtain ⟨hr,hc,_⟩ := normalize_spec (hx.rawAdd hy) (product_bound hx.2 hy.2)
  refine ⟨?_,charged_le hc⟩
  simpa only [encode,plus,scratch,Rat.num_add,Rat.den_add] using hr

theorem times_spec (hx : Fits W x) (hy : Fits W y) :
    let r := times W (encode x) (encode y)
    r.1 = encode (x*y) ∧ charged W r.2 ≤ arithmeticFee W := by
  have h : (x.num*y.num).natAbs < 2^scratch W := by
    rw [Int.natAbs_mul]
    exact product_bound hx.1 hy.1
  obtain ⟨hr,hc,_⟩ := normalize_spec h (product_bound hx.2 hy.2)
  refine ⟨?_,charged_le hc⟩
  simpa only [encode,times,Rat.num_mul,Rat.den_mul] using hr

theorem compareLE_spec (x y : ℚ) : compareLE (encode x) (encode y) = true ↔ x ≤ y := by
  exact (decide_eq_true_iff).trans (Rat.le_iff x y).symm

end LightEFTSpanners.Raw.Binary
