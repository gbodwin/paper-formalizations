import Repair.Charge
noncomputable section
namespace Directed.Pace
open Finset Adaptive Fair Ties Maker
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {P : Finset (Pair V)} {U : Finset V} {w : Family V}
  {B : ℚ} {D : ℕ}

theorem fair_sum {I : Type} (s : Finset I) (bits : ℕ) (f : I → List Bool → ℝ) :
    Code.fair bits (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, Code.fair bits (f i) := by
  induction bits generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Code.fair,ih (fun i l => f i (false::l)),ih (fun i l => f i (true::l)),
      ← sum_add_distrib,div_eq_mul_inv,sum_mul]

def flagged (G : V → V → Prop) [DecidableRel G] (P : Finset (Pair V)) (U : Finset V)
    (w : Family V) (keep : Continue V) (log : Log V) (t : ℕ) (bits : List Bool) :=
  ∃ k ∈ range P.card, ∃ Z,
    Code.read bits (prefixCode G w keep (k+1) log P U) = .emit Z ∧
    alarm G P (dist G (real w)) (k+1) t Z = 1

theorem all_prefixes (v : OK G P U (real w) B) (keep : Continue V) (log : Log V)
    (live : P.Nonempty) (t bits : ℕ) :
    Code.fair bits (fun a => if flagged G P U w keep log t a then 1 else 0) ≤
      P.card * ((Fintype.card V:ℝ)^2 / 2^t) := by
  let c := fun k => prefixCode G w keep (k+1) log P U
  let g := fun k => alarm G P (dist G (real w)) (k+1) t
  let f := fun k a => Code.paid (g k) (Code.read a (c k))
  have nn (k a) : 0 ≤ f k a := by
    unfold f
    cases Code.read a (c k) with
    | fork => exact le_rfl
    | emit Z => change 0 ≤ g k Z; unfold g alarm; split <;> norm_num
  have h (a : List Bool) (_ : a.length = bits) :
      (if flagged G P U w keep log t a then (1:ℝ) else 0) ≤ ∑ k ∈ range P.card, f k a := by
    split
    next e =>
      obtain ⟨k,hk,Z,read,q⟩ := e
      apply le_trans _ (single_le_sum (fun i _ => nn i a) hk)
      change 1 ≤ Code.paid (g k) (Code.read a (prefixCode G w keep (k+1) log P U))
      rw [read]
      exact q.ge
    exact sum_nonneg (fun j _ => nn j a)
  apply (Code.monotone bits _ _ h).trans
  rw [fair_sum]
  have e (k) (hk : k ∈ range P.card) :
      Code.fair bits (f k) ≤ (Fintype.card V:ℝ)^2 / 2^t :=
    (fixed v keep log live (mem_range.mp hk) t).2 bits
  exact (sum_le_sum e).trans_eq (by simp [nsmul_eq_mul])

theorem simultaneous (v : OK G P U (real w) B) (keep : Continue V) (log : Log V)
    (live : P.Nonempty) (hn : Fintype.card V ≤ 2^D) (C bits : ℕ) :
    Code.fair bits (fun a => if flagged G P U w keep log (D*(C+4)) a then 1 else 0) ≤
      1/(Fintype.card V:ℝ)^C := by
  apply (all_prefixes v keep log live _ bits).trans
  have p : 0 < (Fintype.card V:ℝ) := by
    obtain ⟨x,_⟩ := live
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x.1⟩)
  have q : (P.card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by
    exact_mod_cast (card_le_univ P).trans_eq (by simp [Pair,pow_two])
  have n : (Fintype.card V:ℝ) ≤ 2^D := by exact_mod_cast hn
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_mul]
  calc
    _ ≤ (Fintype.card V:ℝ)^2 * (Fintype.card V:ℝ)^2 * (Fintype.card V:ℝ)^C := by gcongr
    _ = (Fintype.card V:ℝ)^(C+4) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr
end Directed.Pace
