import Ram.Wires
namespace Directed.Ram
open Serial Difference Maker

def bits (n C : ℕ) := 18+((C+1).log2+1)+((n+1).log2+1)*13
theorem magnitude (n C : ℕ) : ceiling n C ≤ 2^18*(C+1)*(n+1)^13 := by
  rw [expanded]
  unfold base slope
  ring_nf
  gcongr <;> decide

theorem pointers (n C : ℕ) : ceiling n C < 2^bits n C := by
  apply (magnitude n C).trans_lt
  unfold bits
  rw [pow_add,pow_add,pow_mul]
  have a := Nat.lt_log2_self (n:=C+1)
  have b := Nat.lt_log2_self (n:=n+1)
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_left a (by decide))
    (Nat.pow_le_pow_left b.le 13) (by positivity)

/-- A cursor counts the initialized prefix. Released slots are never reused. -/
def claim (limit count cursor : ℕ) : Option ℕ :=
  if cursor+count ≤ limit then some (cursor+count) else none
def arena (limit : ℕ) : List ℕ → ℕ → Option ℕ
  | [],c => some c
  | k::l,c => (claim limit k c).bind (arena limit l)

theorem arena_spec {l : List ℕ} {c N : ℕ} (h : c+l.sum ≤ N) :
    arena N l c = some (c+l.sum) := by
  induction l generalizing c with
  | nil => simp [arena]
  | cons a l ih =>
    rw [List.sum_cons,← Nat.add_assoc] at h
    rw [arena,claim,ite_eq_left ((Nat.le_add_right ..).trans h),Option.bind_some,
        ih h,List.sum_cons,Nat.add_assoc]

def regions (n C : ℕ) :=
  let k := Maker.rounds n*(C+1)
  let b := lengthBound n C
  [front n k b,k*startFee n,k*(n^2*stepFee n),rate n*b,finalFee n k]
theorem regions_eq (n C : ℕ) :
    (regions n C).sum = total n (Maker.rounds n*(C+1)) (lengthBound n C) := by
  simp only [regions,List.sum_cons,List.sum_nil,total,trialFee]
  ring

def zeroFill : ℕ → Paid (List Bool)
 | 0 => ([],1)
 | k+1 => let t := zeroFill k; (false::t.1,t.2+4)
theorem zeroFill_eq (k : ℕ) :
    zeroFill k = (List.replicate k false,1+k*4) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeroFill,ih,List.replicate_succ,Nat.succ_mul,Nat.add_assoc]

theorem allocate {n : ℕ} (hn : 0 < n) (C : ℕ) :
    let m := (regions n C).sum
    arena (ceiling n C) (regions n C) 0 = some m ∧
    (zeroFill m).1.length = m ∧ (zeroFill m).2 ≤ 1+ceiling n C*4 ∧ m < 2^bits n C := by
  intro m
  have h : m ≤ ceiling n C := (regions_eq ..).trans_le (major hn C)
  rw [zeroFill_eq,List.length_replicate]
  refine ⟨?_,rfl,Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _,h.trans_lt (pointers ..)⟩
  simpa using arena_spec (c:=0) (l:=regions n C) (N:=ceiling n C) (by simpa using h)
end Directed.Ram
