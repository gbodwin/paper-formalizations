import LightEFTSpanners.CorrectedRawAlgorithms

/-! Numerator magnitude and denominator widths. The sum bound uses
the actual normalized rational operations and also bounds the unreduced
products used for cross multiplication. The sign is stored separately. -/
namespace LightEFTSpanners.Raw
open CorrectedRuntime

def Fits (b : ℕ) (x : ℚ) : Prop := x.num.natAbs < 2^b ∧ x.den < 2^b

namespace Fits
variable {b c : ℕ} {x y : ℚ}

theorem widen (hx : Fits b x) (h : b ≤ c) : Fits c x :=
  let hm := Nat.pow_le_pow_right (by decide : 0 < 2) h
  ⟨hx.1.trans_le hm,hx.2.trans_le hm⟩

theorem zero : Fits 1 0 := by norm_num [Fits]
theorem one : Fits 1 1 := by norm_num [Fits]
theorem two : Fits 2 2 := by norm_num [Fits]

theorem natCast {k : ℕ} (hk : k < 2^b) (hb : 0 < b) : Fits b k := by
  simpa [Fits] using And.intro hk (Nat.one_lt_two_pow hb.ne')

theorem cross (hx : Fits b x) (hy : Fits c y) :
    (x.num * y.den).natAbs < 2^(b+c) := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx.1 hy.2

theorem rawAdd (hx : Fits b x) (hy : Fits c y) :
    (x.num * y.den + y.num * x.den).natAbs < 2^(b+c+1) := by
  refine (Int.natAbs_add_le ..).trans_lt ?_
  rw [pow_succ,mul_two]
  exact Nat.add_lt_add (hx.cross hy) ((Nat.add_comm c b) ▸ hy.cross hx)

theorem add (hx : Fits b x) (hy : Fits c y) : Fits (b+c+1) (x+y) := by
  constructor
  · rw [Rat.num_add]
    exact (Int.natAbs_ediv_le_natAbs ..).trans_lt (hx.rawAdd hy)
  · rw [Rat.den_add]
    refine (Nat.div_le_self ..).trans_lt ?_
    rw [pow_succ,pow_add]
    exact (Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2).trans_le (Nat.le_mul_of_pos_right _ (by decide))

theorem mul (hx : Fits b x) (hy : Fits c y) : Fits (b+c) (x*y) := by
  constructor
  · rw [Rat.num_mul]
    refine (Int.natAbs_ediv_le_natAbs ..).trans_lt ?_
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx.1 hy.1
  · rw [Rat.den_mul,pow_add]
    exact (Nat.div_le_self ..).trans_lt (Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2)

theorem neg (hx : Fits b x) : Fits b (-x) := by
  simpa [Fits] using hx

theorem stretch {eps : ℚ} {k : ℕ} (he : Fits b eps) (hk : k < 2^b) (hb : 0 < b) :
    Fits (2*b+6) (introStretch eps k) := by
  rw [introStretch,sub_eq_add_neg]
  exact ((((one.add he).mul (two.mul (natCast hk hb))).add one.neg)).widen (by omega)

theorem limit {eps : ℚ} {k : ℕ} (he : Fits b eps) (hk : k < 2^b) (hb : 0 < b)
    (hx : Fits b x) : Fits (3*b+6) (introStretch eps k * x) :=
  ((stretch he hk hb).mul hx).widen (by omega)

end Fits

variable {n : ℕ}

def Encoded (xs : List (Row n)) (b : ℕ) : Prop :=
  0 < b ∧ ∀ r ∈ xs, r.id < 2^b ∧ Fits b r.weight

theorem encoded_weight {xs : List (Row n)} {b : ℕ} (hv : Valid xs) (he : Encoded xs b)
    (e : Key n) : Fits b (weight xs e) := by
  by_cases hm : e ∈ xs.map Row.key
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    rw [weight_at hv.2.1 hr]
    exact (he.2 r hr).2
  · rw [weight_absent hm]
    exact Fits.zero.widen he.1

end LightEFTSpanners.Raw
