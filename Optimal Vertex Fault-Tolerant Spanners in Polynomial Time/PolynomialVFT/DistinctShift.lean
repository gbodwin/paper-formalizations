import PolynomialVFT.Multiplier

namespace PolynomialVFT.Conditional
open Finset Separate
variable {q n t k L u b : ℕ}

/-- Two base-t digits encode the list position. -/
def stamp (t i : ℕ) (j : Fin 2) : ZMod t :=
  if j.val = 0 then (i : ZMod t) else ↑(i/t)

def tag (t i : ℕ) (z : ZMod q) : ZMod q :=
  if h : z.val/t < 2 then
    ↑(t*(z.val/t) + ((z.val : ZMod t) + stamp t i ⟨_,h⟩).val)
  else z

structure Descriptor (q : ℕ) where
  shifts : Row q
  position : ℕ

def read (b : Batch q) (i : ℕ) : Descriptor q := ⟨row b i,i⟩

def evaluate (d : Descriptor q) (x : ℕ) := tag (q/2) d.position (raw d.shifts x)

/-- Supply the trained batch once. No training takes place during queries. -/
def family (b : Batch q) (i : Fin k) (x : Fin n) := evaluate (read b i.val) x.val

theorem zero_bias (w : Row q) : bias w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [bias,ih]

theorem first_block (w : Row q) {x : ℕ} (h : x < q) : raw w x = ↑x := by
  rw [raw,Nat.div_eq_of_lt h,zero_bias,add_zero]

variable [NeZero t] [NeZero q]

theorem tagged (i : ℕ) (z : ZMod q) : tag t i z = rotate (stamp t i) z := by
  unfold tag rotate rotateRaw
  split <;> simp

omit [NeZero q] in
theorem stamp_inj (hk : k ≤ t^2) {i j : Fin k} (he : stamp t i.val = stamp t j.val) :
    i = j := by
  have hd : digits t 2 i.val = digits t 2 j.val := by
    funext a
    have hv := congrFun he a
    fin_cases a <;> exact hv
  exact Fin.ext (digits_injective (NeZero.pos t) _ (i.isLt.trans_le hk) (j.isLt.trans_le hk) hd)

theorem tag_inj (ht : 2*t ≤ q) (i : ℕ) : Function.Injective (tag (q := q) t i) := by
  simp_rw [Function.Injective,tagged]
  exact rotate_inj ht (stamp t i)

omit [NeZero t] in
theorem distinct_rows (hq : 0 < q/2) (hn : q ≤ n) (hk : k ≤ (q/2)^2) (z : Batch q) :
    Function.Injective (family (k := k) (n := n) z) := by
  have : NeZero (q/2) := ⟨hq.ne'⟩
  intro i j he
  apply stamp_inj hk
  apply rotate_distinct (Nat.mul_div_le q 2)
  funext a
  have hd := congrFun he (⟨a.val,a.val_lt.trans_le hn⟩ : Fin n)
  simpa only [family,read,evaluate,first_block _ a.val_lt,ZMod.natCast_zmod_val,tagged] using hd

omit [NeZero t] in
theorem buckets (hq : 0 < q/2) (z : Batch q) (i : Fin k) (y : ZMod q) :
    count (fun x : Fin n => family z i x = y) ≤ (n-1)/q+1 := by
  have : NeZero (q/2) := ⟨hq.ne'⟩
  rw [count_def,← Fintype.card_fin ((n-1)/q+1),← card_univ]
  apply card_le_card_of_injOn (fun x : Fin n => (⟨x.val/q,
    Nat.lt_succ_of_le (Nat.div_le_div_right (by have := x.isLt;omega))⟩ : Fin ((n-1)/q+1)))
  · exact fun _ _ => mem_univ _
  intro x hx a ha he
  have hh : x.val/q = a.val/q := congrArg Fin.val he
  have ht := (mem_filter.mp hx).2.trans (mem_filter.mp ha).2.symm
  exact Fin.ext (single (row z i.val) hh (tag_inj (Nat.mul_div_le q 2) i.val ht))

omit [NeZero t] in
theorem enough (hq : 0 < q/2) (hn : n ≤ q*2^L) (hb : 0 < b)
    (test : passes q n u k b) (x y : Fin n) (he : x ≠ y) :
    count (fun i : Fin k => family (train q n u L k) i x = family (train q n u L k) i y) < b := by
  have : NeZero (q/2) := ⟨hq.ne'⟩
  have hi (i : Fin k) :
      family (train q n u L k) i x = family (train q n u L k) i y ↔
      base q n u L k i x = base q n u L k i y :=
    (tag_inj (Nat.mul_div_le q 2) i.val).eq_iff
  rw [count_congr hi]
  exact sufficient hn hb test x y he

end PolynomialVFT.Conditional
