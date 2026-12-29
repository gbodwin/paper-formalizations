import PolynomialVFT.Modular

namespace PolynomialVFT.Conditional
open Finset
variable {q : ℕ} [NeZero q]

abbrev Row (q : ℕ) := List (ZMod q)

/-- Digits and shift coefficients are least-significant first. -/
def bias : Row q → ℕ → ZMod q
  | [], _ => 0
  | a::w, b => (if b%2 = 0 then 0 else a) + bias w (b/2)

def raw (w : Row q) (x : ℕ) : ZMod q := (x : ZMod q) + bias w (x/q)
def remBlock (w : Row q) (x : ℕ) := x/q/2^w.length

/-- q times the conditional probability of a collision after choosing
a prefix. Unresolved pairs contribute one. -/
def signal (w : Row q) (x y : ℕ) :=
  if remBlock w x = remBlock w y then
    if raw w x = raw w y then q else 0
  else 1

omit [NeZero q] in
theorem bias_append (w : Row q) (b : ℕ) (a : ZMod q) :
    bias (w ++ [a]) b = bias w b + (if b/2^w.length%2 = 0 then 0 else a) := by
  induction w generalizing b with
  | nil => simp [bias]
  | cons c w ih =>
    simp only [List.cons_append,bias,ih,List.length_cons,pow_succ',Nat.div_div_eq_div_mul,add_assoc]

omit [NeZero q] in
theorem raw_append (w : Row q) (x : ℕ) (a : ZMod q) :
    raw (w ++ [a]) x = raw w x + (if remBlock w x%2 = 0 then 0 else a) := by
  unfold raw remBlock
  rw [bias_append,add_assoc]

omit [NeZero q] in
theorem rem_append (w : Row q) (x : ℕ) (a : ZMod q) :
    remBlock (w ++ [a]) x = remBlock w x/2 := by
  simp [remBlock,Nat.div_div_eq_div_mul,pow_succ,mul_assoc]

theorem resolve (b c : ZMod q) :
    (∑ a : ZMod q, if b + a = c then q else 0) = q := by
  have he (a : ZMod q) : b + a = c ↔ a = c-b := by rw [add_comm,eq_sub_iff_add_eq]
  simp_rw [he]
  simp

theorem fair (w : Row q) (x y : ℕ) :
    (∑ a : ZMod q, signal (w ++ [a]) x y) = q * signal w x y := by
  simp only [signal,rem_append,raw_append]
  by_cases he : remBlock w x = remBlock w y
  · simp [he,ZMod.card]
  by_cases ht : remBlock w x/2 = remBlock w y/2
  · have h : (remBlock w x%2 = 0 ∧ remBlock w y%2 ≠ 0) ∨
        (remBlock w x%2 ≠ 0 ∧ remBlock w y%2 = 0) := by omega
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · simp only [ht,↓reduceIte,hx,hy,he,add_zero,mul_one]
      simp_rw [eq_comm (a := raw w x)]
      exact resolve _ _
    · simpa only [ht,↓reduceIte,hx,hy,he,add_zero,mul_one] using
        (resolve (raw w x) (raw w y))
  · simp [ht,he,ZMod.card]

omit [NeZero q] in
theorem single (w : Row q) {x y : ℕ} (he : x/q = y/q) (hh : raw w x = raw w y) : x = y := by
  simp only [raw,he] at hh
  have hv := congrArg ZMod.val (add_right_cancel hh)
  simp only [ZMod.val_natCast] at hv
  rw [← Nat.div_add_mod x q,he,hv,Nat.div_add_mod]

omit [NeZero q] in
theorem initial {x y : ℕ} (he : x ≠ y) : signal ([] : Row q) x y ≤ 1 := by
  unfold signal
  split
  · rename_i h
    have hz : x/q = y/q := by simpa [remBlock] using h
    rw [ite_eq_right (fun e => he (single _ hz e))]
    omega
  · exact le_rfl

theorem final_signal {n x y : ℕ} (w : Row q) (hn : n ≤ q*2^w.length)
    (hx : x < n) (hy : y < n) :
    signal w x y = if raw w x = raw w y then q else 0 := by
  have h (z : ℕ) (hz : z < n) : remBlock w z = 0 :=
    Nat.div_eq_of_lt ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
      ((hz.trans_le hn).trans_eq (Nat.mul_comm _ _)))
  rw [signal,h x hx,h y hy,ite_eq_left rfl]

end PolynomialVFT.Conditional
