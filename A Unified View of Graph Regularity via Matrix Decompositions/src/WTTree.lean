import WTAll
open Finset
namespace GraphRegularity.WT
open Machine Algorithmic TableRun

def levels : ℕ → ℕ → Timed ℕ
  | 0,_ => (0,1)
  | k+1,n =>
    if n ≤ 1 then (0,1)
    else
      let t := levels k ((n+1)/2)
      (t.1+1,t.2+5)

theorem levels_ok {n k : ℕ} (h : n ≤ k) :
    (levels k n).1 = Nat.clog 2 n ∧ (levels k n).2 ≤ 5*k+1 := by
  induction k generalizing n with
  | zero => simp [levels,Nat.eq_zero_of_le_zero h]
  | succ k ih =>
    rw [levels]
    split
    next yes => simp [Nat.clog_of_right_le_one yes]
    next no =>
      obtain ⟨v,t⟩ := ih (n := (n+1)/2) (by omega)
      dsimp only
      rw [v,Nat.clog_of_one_lt (by decide : 1 < 2) (show 1 < n by omega),
        show n + 2 - 1 = n+1 by omega]
      exact ⟨rfl,by omega⟩

def twice : ℕ → ℕ
  | 0 => 1
  | k+1 => let t := twice k; t+t

theorem twice_eq (h : ℕ) : twice h = 2^h := by
  induction h with
  | zero => rfl
  | succ k ih => rw [twice,ih,pow_succ,mul_two]

variable {V : Type} (v : V)
def grow : ℕ → List V → Timed (Dynamic.Tree V × ℕ)
  | 0,xs => ((.leaf (xs.headD v),0),5)
  | k+1,xs =>
    let s := twice k
    let u := 8*xs.length + 3*k + 24
    if xs.length ≤ s then
      let t := grow k xs
      (t.1,t.2+u)
    else
      let t := grow k (xs.take s)
      let r := grow k (xs.drop s)
      ((.fork t.1.1 r.1.1,max t.1.2 r.1.2 + 1),t.2+r.2+u)

theorem grow_eq (h : ℕ) (xs : List V) :
    (grow v h xs).1 = (splitTree v h xs,depth (splitTree v h xs)) := by
  induction h generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [grow,splitTree]
    dsimp only
    rw [twice_eq]
    split <;> simp only [ih,depth]

def tick (n : ℕ) := 8*n+3*n+24
theorem grow_time {n h : ℕ} (hc : h ≤ n) {xs : List V} (hs : xs.length ≤ n) :
    (grow v h xs).2 ≤ 2^h*(h+1)*tick n := by
  induction h generalizing xs with
  | zero => simp [grow,tick]
  | succ h ih =>
    have main : 2^h*(h+1)*tick n+2^h*(h+1)*tick n+tick n ≤ 2^(h+1)*(h+1+1)*tick n := by
      have p : 1 ≤ 2^h := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have g := Nat.mul_le_mul_right (tick n) p
      rw [pow_succ]
      nlinarith
    have u : 8*xs.length+3*h+24 ≤ tick n := by unfold tick; omega
    rw [grow]
    dsimp only
    split
    · exact (Nat.add_le_add ((ih (by omega) hs).trans (Nat.le_add_right _ _)) u).trans main
    · exact (Nat.add_le_add (Nat.add_le_add
        (ih (by omega) (by rw [List.length_take]; omega))
        (ih (by omega) (by rw [List.length_drop]; omega))) u).trans main

def prepare (xs : List V) :=
  let h := levels xs.length xs.length
  let t := grow v h.1 xs
  (t.1,h.2+t.2+4*xs.length+6)

def prep (n : ℕ) := (5*n+1) + 2*(n+1)*(n+1)*tick n + 4*n+6

theorem prep_ok (xs : List V) :
    (prepare v xs).1 = (make v xs,depth (make v xs)) ∧
    (prepare v xs).2 ≤ prep xs.length := by
  obtain ⟨eq,cost⟩ := levels_ok (le_refl xs.length)
  have h : Nat.clog 2 xs.length ≤ xs.length := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := xs.length)).le
  unfold prepare
  dsimp only
  rw [eq]
  refine ⟨grow_eq v _ _,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add cost ?_) _) _⟩
  exact (grow_time v h (le_refl _)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Learn.clog_bound _) (Nat.succ_le_succ h)))

end GraphRegularity.WT
