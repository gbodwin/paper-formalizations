import Spanning.TotalNumerical

namespace Spanning.Total
open Memory.CPU

/-- The bound depends on the first adequate exponent even if the loop
initially has a much larger fuel supply. -/
theorem exact_width (m f k : ℕ) (fit : Nat.clog 2 m ≤ k+f) :
    (doubleLoop m f k (2^k)).steps ≤ 7*(Nat.clog 2 m-k)+2 := by
  induction f generalizing k with
  | zero =>
    exact (double_correct m 0 k (2^k)).2.trans (by omega)
  | succ f ih =>
    by_cases h : 2^k < m
    · have lt' : k < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h
      have a := ih (k+1) (by omega)
      simp only [doubleLoop,seq_steps,lt,test,add,iterate,decide_eq_true_eq,h,ite_true,
        show 2^k+2^k = 2^(k+1) by rw [pow_succ]; omega]
      omega
    · simp [doubleLoop,lt,test,h]

def product (a b : ℕ) : Memory.CPU.Task ℕ := ⟨a*b,1⟩
def quotient (a b : ℕ) : Memory.CPU.Task ℕ := ⟨a/b,1⟩

def parameters (n A B : ℕ) : Memory.CPU.Task (ℕ × ℕ) := do
  let l ← doubleLoop n n 0 1
  let L := l.getD 0
  let t ← add n 1
  let a ← product A t
  let b ← lt a B
  let small ← test b
  if small then
    let d ← product L t
    pure (L,d)
  else
    let d ← product L B
    let c ← add d A
    let u ← sub c 1
    let q ← quotient u A
    pure (L,q)

theorem parameters_ok (n A B : ℕ) :
    let L := Nat.clog 2 n
    (parameters n A B).val = (L,rounded A B n L) ∧
      (parameters n A B).steps ≤ startup n := by
  have hn : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have val : (doubleLoop n n 0 1).val = some (Nat.clog 2 n) :=
    (double_correct ..).1.trans ((Random.width_eq ..).1.trans (ite_eq_left hn))
  have time : (doubleLoop n n 0 1).steps ≤ 7*Nat.clog 2 n+2 :=
    by simpa using exact_width n n 0 (by omega)
  by_cases h : A*(n+1) < B
  · simp [parameters,rounded,product,add,lt,test,val,h,not_le.mpr h,startup]
    omega
  · simp [parameters,rounded,product,quotient,add,sub,lt,test,val,h,le_of_not_gt h,startup]
    omega

end Spanning.Total
