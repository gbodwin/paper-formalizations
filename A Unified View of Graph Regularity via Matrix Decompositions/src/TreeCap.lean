import TreeState
namespace GraphRegularity.Gate.Balanced
open Key.Post
variable (n i m r c t : ℕ)
theorem initT (x : ℕ) :
    Within step x (.init x n i m r) (.init 0 (n+x) (i+x) (m+x) (r+x)) := by
  induction x generalizing n i m r with
  | zero => exact .exactT (.refl _)
  | succ x ih =>
    simp only [show ∀ k : ℕ, k+(x+1)=k+1+x by intro;omega]
    exact .cons rfl (ih _ _ _ _)
theorem double :
    Within step (c+1) (.twice n i m r c t) (.grow n i m (r-c) (t+2*c)) := by
  induction c generalizing t r with
  | zero => rw [mul_zero,add_zero];exact .one rfl
  | succ c ih =>
    rw [show t+2*(c+1)=t+2+2*c by omega,show r-(c+1)=r-1-c by omega]
    exact .cons rfl (ih _ _)
theorem grow (h : ℕ) (hh : h ≤ Nat.clog 2 n) :
    Within step (h*(n+2)) (.grow n n n (n-1) 1)
      (.grow n n n (n-2^h) (2^h)) := by
  induction h with
  | zero => rw [pow_zero,zero_mul];exact .exactT (.refl _)
  | succ h ih =>
    have le : 2^h < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hh
    have k := double n n n (n-2^h) (2^h) 0
    rw [zero_add,← pow_succ',show n-2^h-2^h=n-2^(h+1) by rw [pow_succ];omega] at k
    rw [Nat.succ_mul]
    apply (ih (by omega)).trans
    refine (Within.cons ?_ k).mono (by omega)
    cases e : n-2^h with
    | zero => omega
    | succ _ => rfl

def start (n : ℕ) := State.init n 0 0 0 0
def setup (n : ℕ) := n+(n*(n+2)+1+1)
theorem boot [NeZero n] :
    Within step (setup n) (start n) (.call n n n (2^Nat.clog 2 n) [] []) := by
  have pos := NeZero.ne n
  have a := initT 0 0 0 0 n
  simp only [zero_add] at a
  have b := grow n (Nat.clog 2 n) le_rfl
  have lo := Nat.le_pow_clog (by decide : 1 < 2) n
  have hi : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=n)).le
  rw [Nat.sub_eq_zero_of_le lo] at b
  refine a.trans (.cons ?_ ((b.mono (Nat.mul_le_mul_right _ hi)).trans (.one rfl)))
  cases n with
  | zero => omega
  | succ _ => rfl

theorem cap [NeZero n] : 2^Nat.clog 2 n ≤ 2*n := by
  cases e : Nat.clog 2 n with
  | zero => have u := NeZero.ne n;rw [pow_zero];omega
  | succ h =>
    have l : h < Nat.clog 2 n := by omega
    rw [pow_succ]
    have u := Nat.pow_lt_of_lt_clog (b:=2) l
    omega
end GraphRegularity.Gate.Balanced
