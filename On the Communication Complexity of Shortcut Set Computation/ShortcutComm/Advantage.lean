import ShortcutComm.Rectangle

/-! Sum over accepting labels, all coordinates and both choices of
selector. This bounds the deterministic distinguishing advantage
before any averaging over the protocol's own public randomness. -/

namespace ShortcutComm.Info
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ} {f : Cube I → Cube I → Label r}
  {θ : ℝ}

def bit (b : Bool) : ℝ := if b then 1 else 0

def gap (f : Cube I → Cube I → Label r) (dec : Label r → Bool)
    (z : Cube I) (i : I) (w : Cube I) :=
  bit (dec (plant f z i false false w)) - bit (dec (plant f z i true true w))

theorem tally (f : Cube I → Cube I → Label r) (dec : Label r → Bool)
    (z : Cube I) (i : I) (a b : Bool) :
    (∑ w, bit (dec (plant f z i a b w))) =
      ∑ t, bit (dec t) * mass f z i t a b := by
  simp only [mass,mul_sum]
  rw [sum_comm (γ := Label r)]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single_of_mem (plant f z i a b w) (mem_univ _) (by
    intro t _ ht; simp [indicator,Ne.symm ht])]
  simp [indicator]

theorem gap_le (hf : Rect f) (dec : Label r → Bool) (z : Cube I) (i : I) :
    (∑ w, gap f dec z i w) ≤ 2 * (signal (base f z) i + signal (base f (flip i z)) i) := by
  unfold gap signal
  rw [sum_sub_distrib,tally,tally,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro t _
  cases ht : dec t with
  | false => simp only [bit,Bool.false_eq_true,↓reduceIte,zero_mul,sub_zero]; positivity
  | true => simpa [bit] using mass_gap hf z i t

theorem flip_sum (f : Cube I → Cube I → Label r) :
    (∑ z, ∑ i, signal (base f (flip i z)) i) = ∑ z, ∑ i, signal (base f z) i := by
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun z i => signal (base f z) i)]
  exact sum_congr rfl fun i _ => (flip i).sum_comp (fun z => signal (base f z) i)

theorem deterministic (hf : Rect f) (dec : Label r → Bool)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) :
    θ * (∑ z, ∑ i, ∑ w, gap f dec z i w) ≤
      4 * (volume I)^2 * (r + Fintype.card I * (2*θ^2)) := by
  have h := sum_le_sum (s := univ) fun z _ =>
    sum_le_sum (s := univ) fun i _ => gap_le hf dec z i
  simp only [← mul_sum,sum_add_distrib] at h
  rw [flip_sum] at h
  have hs := sum_le_sum (s := univ) fun z _ => total_signal h0 h1 (base f z)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hs
  change _ ≤ volume I * _ at hs
  apply le_trans (mul_le_mul_of_nonneg_left h h0)
  linarith

end
end ShortcutComm.Info
