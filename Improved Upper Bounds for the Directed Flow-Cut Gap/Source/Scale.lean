import Ram.Main
namespace Directed.Source
open Maker

def digit (n : ℕ) := n.log2.log2
def epochs (n : ℕ) := (3*rounds n)/digit n+1

theorem quadratic (a : ℕ) (h : 4 ≤ a) : a^2 ≤ 2^a := by
  induction a, h using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ 2 a]; nlinarith

theorem large {n k : ℕ} (h : 2^(2^(4+400*k)) ≤ n) :
    2 ≤ n ∧ 4+400*k ≤ digit n := by
  have hn : 2 ≤ n := (Nat.le_self_pow (by positivity : 2^(4+400*k)≠0) 2).trans h
  have d := (Nat.le_log2 (show n≠0 by omega)).mpr h
  have q : 0 < n.log2 := (by positivity : 0 < 2^(4+400*k)).trans_le d
  exact ⟨hn,(Nat.le_log2 q.ne').mpr d⟩

theorem scale {n : ℕ} (hn : 2 ≤ n) (h : 4 ≤ digit n) :
    0 < epochs n ∧ rounds n ≤ 2^epochs n ∧
    3*rounds n < digit n*epochs n ∧ digit n*epochs n ≤ 8*n.log2 := by
  have hd := (Nat.le_log2 (show n≠0 by omega)).mpr (show 2^1 ≤ n from hn)
  have u : 2^digit n ≤ n.log2 := Nat.log2_self_le (by omega)
  have w := (quadratic _ h).trans u
  have a := Nat.lt_mul_div_succ (3*rounds n) (show 0 < digit n by omega)
  have x : 3*rounds n < digit n*epochs n := a
  have f : digit n < epochs n := by
    by_contra! e
    have t := Nat.mul_le_mul_left (digit n) e
    unfold rounds at *
    nlinarith
  have m := Nat.mul_div_le (3*rounds n) (digit n)
  refine ⟨by omega,?_,x,?_⟩
  · exact (Nat.lt_log2_self (n:=n.log2)).trans_le (Nat.pow_le_pow_right (by decide) f)
  unfold epochs
  rw [Nat.mul_add,Nat.mul_one]
  unfold rounds at *
  have v := Nat.lt_two_pow_self (n:=digit n)
  omega

theorem log_range {n : ℕ} (h : 0 < n) :
    (n.log2:ℝ) ≤ logTwo n ∧ logTwo n ≤ (rounds n:ℝ) := by
  have q (k : ℕ) : logTwo n < (k:ℝ) ↔ n < 2^k := by simpa using log_spec h k 1
  exact ⟨le_of_not_gt (fun e => ((q _).mp e).not_ge (Nat.log2_self_le h.ne')),
    ((q _).mpr Nat.lt_log2_self).le⟩

theorem admissible {n : ℕ} (hn : 2 ≤ n) (h : 4 ≤ digit n) :
    (n:ℝ)^3 < logTwo n ^ epochs n := by
  have d := (Nat.le_log2 (show n≠0 by omega)).mpr (show 2^1 ≤ n from hn)
  have u : 2^digit n ≤ n.log2 := Nat.log2_self_le (by omega)
  have a := (scale hn h).2.2.1
  have t : n^3 < n.log2 ^ epochs n := calc
    _ ≤ (2^rounds n)^3 := Nat.pow_le_pow_left Nat.lt_log2_self.le _
    _ = 2^(3*rounds n) := by rw [← pow_mul,Nat.mul_comm]
    _ < 2^(digit n*epochs n) := Nat.pow_lt_pow_right (by decide) a
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left u _
  exact (show (n:ℝ)^3 < (n.log2:ℝ)^epochs n by exact_mod_cast t).trans_le
    (pow_le_pow_left₀ (by positivity) (log_range (by omega : 0<n)).1 _)
end Directed.Source
