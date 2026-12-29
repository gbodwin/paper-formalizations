import Finite
namespace Directed.Difference
open Fair Adaptive Online Maker Ties Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {n C m : ℕ} {L : ℝ}

omit [Fintype V] [LinearOrder V] [DecidableRel G] in
theorem up (Y : Finset V) :
    Program.Transversal G (⌈L⌉₊:ℝ) Y ↔ Program.Transversal G L Y := by
  unfold Program.Transversal
  simp only [Nat.cast_le,Nat.ceil_le]

def deliver (K C : ℕ) (t : List Bool) : Finset V :=
  (result (online G (policy G) K (C+1)) t).getD univ

def lengthBound (n C : ℕ) := limitBits n (Fair.height n (rounds n) (C+1)) (C+1)

noncomputable def tooLarge (n m : ℕ) (L : ℝ) (Y : Finset V) : Prop :=
  ((n:ℝ)/L)^3 * (Adaptive.overhead m (rounds n) (logTwo n))^2 < (Y.card:ℝ)^2

omit [LinearOrder V] [DecidableRel G] in
theorem all_ok (pos : 0 < L) : Program.Transversal G L univ := by
  intro a b far l path
  have h := pos
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (show l ≠ [] from fun e => by
      have := far l path; simp [e] at this; linarith)
    exact ⟨x,hx,mem_univ _⟩


theorem deadline (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ L) (hu : L ≤ Fintype.card V)
    (he : (Fintype.card V:ℝ)^3 < logTwo (Fintype.card V)^m) (C : ℕ) :
    let N := Fintype.card V
    let out := deliver G ⌈L⌉₊ C
    (∀ t, Program.Transversal G L (out t)) ∧
    Code.fair (lengthBound N C) (fun t => if tooLarge N m L (out t) then 1 else 0)
      ≤ 1/(N:ℝ)^C := by
  intro N out
  let K := ⌈L⌉₊
  have lo := hl.trans (Nat.le_ceil L)
  have pos : 0 < L := by linarith
  have hk : 1 ≤ (K:ℚ) := by exact_mod_cast lo
  have top : ((K:ℚ):ℝ) ≤ N := by simpa [K] using (Nat.ceil_le.mpr hu : K ≤ N)
  let r := online G (policy G) K (C+1)
  let b := lengthBound N C
  have nn : 0 < N := by unfold N; omega
  obtain ⟨q,_,matchq,_,_,works,small,_⟩ := guarantee G (policy G) (legal G) hn hk top he
    (Nat.succ_pos C)
  constructor
  · intro t
    change Program.Transversal G L ((result r t).getD univ)
    cases h : result r t with
    | none => exact all_ok G pos
    | some Y =>
      apply (up G Y).mp
      have w := works t Y h
      simpa [K] using w
  have pend : Online.pending r b ≤ 1/(N:ℝ)^(C+1) := by
    rw [((online_spec G (policy G) K (C+1)).law b (fun _ => True)).2]
    exact timeout nn matchq.depth _
  have major : Code.fair b (fun t => if tooLarge N m L (out t) then 1 else 0) ≤
      seen r b (exceeds N m K) + Online.pending r b := by
    unfold seen Online.pending
    rw [← Code.plus]
    apply Code.monotone
    intro t _
    change (if tooLarge N m L ((result r t).getD univ) then (1:ℝ) else 0) ≤ _
    cases h : result r t with
    | none => simp; split <;> norm_num
    | some Y =>
      have inc : tooLarge N m L Y → exceeds N m K Y := by
        intro e
        apply lt_of_le_of_lt _ e
        have l : L ≤ ((K:ℚ):ℝ) := by simpa [K] using Nat.le_ceil L
        gcongr
      simp only [Option.getD_some,add_zero]
      split
      next h1 => rw [ite_eq_left (inc h1)]
      split <;> norm_num
  apply (major.trans (add_le_add (small b) pend)).trans
  have h : (2:ℝ) ≤ N := by exact_mod_cast hn
  rw [pow_succ,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)^C)]
end Directed.Difference
