import PathDiscrepancy.RankInput
import PathDiscrepancy.Trace

/- §8 page 32, real rectangular matrices. The input is Lemma 8.1 [45]
   in squared form, with the usual ordered Gram spectrum identities.
   S counts all m row squares. The two factors of min and the factor
   of max in the display are kept explicitly. -/
namespace PathDiscrepancy.RMS.Rectangular
open Finset Real
noncomputable section
variable {m n : ℕ}

def first (A : Fin m → Fin n → ℝ) := ∑ j, gram univ A j j
def second (A : Fin m → Fin n → ℝ) :=
  ∑ j, ∑ k, gram univ A j k * gram univ A k j
def S (A : Fin m → Fin n → ℝ) (Y : Finset (Fin n)) (c : Fin n → Bool) :=
  ∑ i, (∑ j ∈ Y, A i j * (sign (c j) : ℝ))^2

def Lemma81 : Prop :=
  ∀ {a b : ℕ} (A : Fin a → Fin b → ℝ), 0 < min a b → 0 < first A →
    ∃ f : ℕ → ℝ, Antitone f ∧ (∀ j, min a b ≤ j → f j = 0) ∧
      (∑ j ∈ range b, f j = first A) ∧ (∑ j ∈ range b, f j ^ 2 = second A) ∧
      ∀ k : ℕ, 0 < k → k ≤ min a b →
        ∃ Y : Finset (Fin b), ∀ c, (k:ℝ)^2 * f (k-1) ≤ 8 * π * (exp 1)^2 * b * S A Y c

theorem display (ext : Lemma81) (A : Fin m → Fin n → ℝ)
    (pos : 0 < min m n) (ht : 0 < first A) :
    ∃ Y : Finset (Fin n), ∀ c,
      first A ^ 5 * m ≤ 128 * π * (exp 1)^2 * (min m n : ℕ)^2 * (max m n : ℕ) *
        (second A)^2 * S A Y c := by
  obtain ⟨f,anti,tail,t,q,hard⟩ := ext A pos ht
  have sub : range (min m n) ⊆ range n := range_mono (min_le_right _ _)
  have t' : ∑ j ∈ range (min m n), f j = first A :=
    (sum_subset sub (fun i _ h => tail i (le_of_not_gt (mt mem_range.mpr h)))).trans t
  have q' : ∑ j ∈ range (min m n), f j ^ 2 = second A := by
    rw [← q]
    apply sum_subset sub
    intro i _ h
    rw [tail i (le_of_not_gt (mt mem_range.mpr h))]
    norm_num
  obtain ⟨K,inc,ne,high,ratio⟩ := spectrum pos ht f t' q'
  obtain ⟨i,hi,le⟩ := select_rank ne anti
  obtain ⟨Y,lower⟩ := hard K.card (card_pos.mpr ne)
    ((card_le_card inc).trans_eq (card_range _))
  have rank := pow_le_pow_left₀ (sq_nonneg _) ratio 2
  have level : first A ≤ 4*(min m n : ℕ)*f (K.card-1) :=
    (high i hi).trans (mul_le_mul_of_nonneg_left le (by positivity))
  refine ⟨Y,fun c => ?_⟩
  have prod : (min m n : ℝ) * max m n = (m : ℝ)*n := by
    rcases le_total m n with h|h
    · rw [min_eq_left (by exact_mod_cast h),max_eq_right (by exact_mod_cast h)]
    rw [min_eq_right (by exact_mod_cast h),max_eq_left (by exact_mod_cast h),mul_comm]
  suffices z : first A ^ 5 ≤ 16*(min m n : ℕ)*(second A)^2 * (8*π*(exp 1)^2*n*S A Y c) by
    apply (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg m)).trans
    calc
      _ = 128*π*(exp 1)^2*(min m n : ℕ)*(second A)^2 * ((m:ℝ)*n)*S A Y c := by ring
      _ ≤ _ := le_of_eq (by rw [← prod]; push_cast; ring)
  calc
    _ = ((first A)^2)^2 * first A := by ring
    _ ≤ (2*K.card*second A)^2 * (4*(min m n : ℕ)*f (K.card-1)) :=
      mul_le_mul rank level ht.le (sq_nonneg _)
    _ = 16*(min m n : ℕ)*(second A)^2 * ((K.card:ℝ)^2*f (K.card-1)) := by ring
    _ ≤ 16*(min m n : ℕ)*(second A)^2 * (8*π*(exp 1)^2*n*S A Y c) :=
      mul_le_mul_of_nonneg_left (lower c) (by positivity)

end
end PathDiscrepancy.RMS.Rectangular
