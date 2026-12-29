import Source.Exponent
noncomputable section
namespace Directed.Source
open Maker Difference
open scoped Classical
def index (n : ℕ) := if 4 ≤ digit n then epochs n else 2*(3*rounds n)
def factor (n : ℕ) := Adaptive.overhead (index n) (rounds n) (logTwo n)

theorem admits {n : ℕ} (hn : 3 ≤ n) : (n:ℝ)^3 < logTwo n ^ index n := by
  unfold index
  split
  next h => exact admissible (by omega) h
  have t : ¬ n^2 < 2^3 := by nlinarith
  have u := le_of_not_gt (mt (log_spec (show 0<n by omega) 3 2).mp t)
  norm_num at u
  have v : (2:ℝ) ≤ logTwo n ^ 2 := by nlinarith
  have q : (n:ℝ) < 2^rounds n := by exact_mod_cast (Nat.lt_log2_self (n:=n))
  calc
    _ < ((2:ℝ)^rounds n)^3 := by gcongr
    _ = 2^(3*rounds n) := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ _ := by rw [pow_mul _ 2]; exact pow_le_pow_left₀ (by norm_num) v _

theorem subpoly (k : ℕ) : ∃ N, ∀ n ≥ N, 0 ≤ factor n ∧ factor n ^ k ≤ n := by
  refine ⟨2^(2^(4+400*k)),fun n h => ?_⟩
  have a := (large h).2
  rw [factor,index,ite_eq_left (show 4 ≤ digit n by omega)]
  exact subpower h

theorem lemma9 {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (hn : 3 ≤ Fintype.card V) {L : ℝ} (hl : 1 ≤ L) (hu : L ≤ Fintype.card V)
    (C : ℕ) :
    let n := Fintype.card V
    let X := fun t => (Ram.result G ⌈L⌉₊ C t).1
    (∀ t, Program.Transversal G L (X t)) ∧
    Fair.Code.fair (lengthBound n C) (fun t =>
      if ((n:ℝ)/L)^3*(factor n)^2 < ((X t).card:ℝ)^2 then 1 else 0) ≤ 1/(n:ℝ)^C := by
  obtain ⟨_,p,q⟩ := Ram.certified G (by omega) hl hu (admits hn) C
  exact ⟨fun t => (p t).2.1,q⟩
end Directed.Source
