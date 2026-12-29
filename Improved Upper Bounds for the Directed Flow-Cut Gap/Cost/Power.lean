import Cost.Word
namespace Directed.Serial
def raise (x : Word) (n : ℕ) : ℕ → Word × ℕ
 | 0 => (x,0)
 | k+1 =>
    let p := raise x n k
    let z := times p.1 n
    (z.1,p.2+z.2)

theorem raise_spec (n w b : ℕ) (hn : 0 < n) (h : n^b < 2^(w+1)) :
    let z := raise (unit w) n b
    z.1.length = w+1 ∧ value z.1 = n^b ∧ z.2 = b*(n*(5*(w+1))) := by
  induction b with
  | zero => simp [raise,unit,zero_spec,value,bit]
  | succ b ih =>
    obtain ⟨l,v,c⟩ := ih ((Nat.pow_le_pow_right hn (Nat.le_succ b)).trans_lt h)
    have e : n*value (raise (unit w) n b).1 < 2^(raise (unit w) n b).1.length := by
      rw [v,l,← pow_succ']; exact h
    obtain ⟨ll,vv,cc⟩ := times_spec _ n e
    simp only [raise,ll,l,vv,v,cc,c,Nat.succ_mul b,pow_succ',and_self]

def below : Word → ℕ → Bool × ℕ
 | [],_ => (true,0)
 | x::xs,0 =>
    let z := below xs 0
    ((!x) && z.1,2+z.2)
 | _::xs,a+1 =>
    let z := below xs a
    (z.1,1+z.2)

theorem below_spec (x : Word) (a : ℕ) :
    ((below x a).1 = true ↔ value x < 2^a) ∧ (below x a).2 ≤ 2*x.length := by
  induction x generalizing a with
  | nil => simp [below,value]
  | cons b x ih =>
    cases a with
    | zero =>
      obtain ⟨v,h⟩ := ih 0
      rw [pow_zero] at v
      simp only [below,value,pow_zero,List.length_cons,Bool.and_eq_true,v]
      cases b <;> simp [bit] <;> omega
    | succ a =>
      obtain ⟨v,h⟩ := ih a
      simp only [below,value,pow_succ,List.length_cons,v]
      cases b <;> simp [bit] <;> omega

def check (n a b : ℕ) :=
  let x := raise (unit (n^5)) n b
  let z := below x.1 a
  (z.1,x.2+z.2)
def gateCost (n : ℕ) := n^4*(n*(5*(n^5+1)))+2*(n^5+1)

theorem check_spec {n a b : ℕ} (hn : 0 < n) (hb : b ≤ n^4) :
    ((check n a b).1 = true ↔ n^b < 2^a) ∧ (check n a b).2 ≤ gateCost n := by
  have upper : n^b < 2^(n^5+1) := by
    calc
      n^b ≤ (2^n)^b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(n*b) := (pow_mul ..).symm
      _ < _ := by
        apply Nat.pow_lt_pow_right (by decide)
        exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left n hb).trans_eq (by ring))
  obtain ⟨l,v,c⟩ := raise_spec n (n^5) b hn upper
  obtain ⟨r,u⟩ := below_spec (raise (unit (n^5)) n b).1 a
  rw [v] at r
  rw [l] at u
  exact ⟨r, Nat.add_le_add (c.trans_le (Nat.mul_le_mul_right _ hb)) u⟩
end Directed.Serial
