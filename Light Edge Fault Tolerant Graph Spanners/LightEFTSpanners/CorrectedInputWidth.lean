import LightEFTSpanners.CorrectedMemoryBudget

/-! Choose the machine precision directly from the binary data.
No supplied bound on rational sizes, vertex labels or edge IDs is
needed to execute a job. n and numeric confidence s enter capacity. -/
namespace LightEFTSpanners.Raw.Binary
variable {n b : ℕ}

def digits (k : ℕ) := k.log2 + 1
def rationalBits (x : ℚ) := max (digits x.num.natAbs) (digits x.den)

def rowBits (xs : List (Row n)) :=
  xs.foldr (fun r z => max (max (digits r.id) (rationalBits r.weight)) z) 1

def inputBits (xs : List (Row n)) (f k : ℕ) (eps eta : ℚ) :=
  max (rowBits xs) (max (max (digits f) (digits k)) (max (rationalBits eps) (rationalBits eta)))

theorem digits_fit {v : ℕ} (h : digits v ≤ b) : v < 2^b :=
  Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) h)

theorem rational_fit {v : ℚ} (h : rationalBits v ≤ b) : Fits b v :=
  ⟨digits_fit ((max_le_iff.mp h).1),digits_fit ((max_le_iff.mp h).2)⟩

theorem rows_fit {xs : List (Row n)} (h : rowBits xs ≤ b) : Encoded xs b := by
  induction xs with
  | nil => exact ⟨h,by simp⟩
  | cons r rs ih =>
    change max (max (digits r.id) (rationalBits r.weight)) (rowBits rs) ≤ b at h
    obtain ⟨ha,hb⟩ := max_le_iff.mp h
    obtain ⟨hp,hm⟩ := ih hb
    refine ⟨hp,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨digits_fit (max_le_iff.mp ha).1,rational_fit (max_le_iff.mp ha).2⟩
    · exact hm _ hv

theorem input_fits (xs : List (Row n)) (f k : ℕ) (eps eta : ℚ) :
    let B := inputBits xs f k eps eta
    Encoded xs B ∧ f < 2^B ∧ k < 2^B ∧ Fits B eps ∧ Fits B eta := by
  have h : inputBits xs f k eps eta ≤ inputBits xs f k eps eta := le_rfl
  conv_lhs at h => unfold inputBits
  simp only [max_le_iff] at h
  exact ⟨rows_fit h.1,digits_fit h.2.1.1,digits_fit h.2.1.2,rational_fit h.2.2.1,
    rational_fit h.2.2.2⟩

def precision (xs : List (Row n)) (f k s : ℕ) (eps eta : ℚ) :=
  capacity n xs.length (inputBits xs f k eps eta) s

theorem precision_fits (xs : List (Row n)) (f k s : ℕ) (eps eta : ℚ) :
    let B := precision xs f k s eps eta
    Encoded xs B ∧ f < 2^B ∧ k < 2^B ∧ Fits B eps ∧ Fits B eta := by
  have h := capacity_ge n xs.length (inputBits xs f k eps eta) s
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
  obtain ⟨he,hf,hk,heps,heta⟩ := input_fits xs f k eps eta
  exact ⟨raise_input he s,hf.trans_le hpow,hk.trans_le hpow,heps.widen h,heta.widen h⟩

end LightEFTSpanners.Raw.Binary
