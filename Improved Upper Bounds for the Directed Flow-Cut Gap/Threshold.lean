import Accepted
noncomputable section
namespace Directed.Accepted
open Finset
variable {I : Type}

def harmonic (m : ℕ) : ℝ := ∑ i ∈ range m, 1/((i:ℝ)+1)
theorem harmonic_le (m : ℕ) : harmonic m ≤ m.log2+2 := by
  have h (k : ℕ) : harmonic (2^k) ≤ k+1 := by
    induction k with
    | zero => simp [harmonic]
    | succ k ih =>
      have e : harmonic (2^(k+1)) = harmonic (2^k) +
          ∑ i ∈ range (2^k), 1/((↑(2^k+i : ℕ):ℝ)+1) := by
        unfold harmonic
        rw [pow_succ,mul_two,sum_range_add]
      rw [e,Nat.cast_succ]
      apply add_le_add ih
      calc
        _ ≤ ∑ _ ∈ range (2^k), 1/(2:ℝ)^k := by
          apply sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith [Nat.cast_nonneg (α:=ℝ) i]
        _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; field_simp
  have r : harmonic m ≤ harmonic (2^(m.log2+1)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_log2_self.le) (fun _ _ _ => by positivity)
  exact r.trans ((h _).trans_eq (by push_cast; ring))

def top (P : Finset I) (δ : I → ℝ) (t : ℝ) := P.filter fun j => t ≤ δ j

theorem integrate (P : Finset I) (δ : I → ℝ) (M : ℝ) (h : 0 ≤ M)
    (cap : ∀ j ∈ P, δ j * (top P δ (δ j)).card ≤ M) :
    ∑ j ∈ P, δ j ≤ M * harmonic P.card := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with z|u
    · simp [z,harmonic]
    obtain ⟨j,a,minimal⟩ := exists_min_image P δ u
    have e : top P δ (δ j) = P := filter_eq_self.mpr minimal
    have k : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr u
    have q : δ j ≤ M * (1/(P.card:ℝ)) := by
      rw [←mul_div_assoc,mul_one,le_div_iff₀ k]
      simpa only [e] using cap j a
    have r := ih _ (erase_ssubset a) (by
      intro i hi
      rcases le_total (δ i) 0 with x|x
      · exact (mul_nonpos_of_nonpos_of_nonneg x (by positivity)).trans h
      apply le_trans _ (cap i (mem_erase.mp hi).2)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
        (filter_subset_filter _ (erase_subset _ _)))) x)
    rw [←sum_erase_add _ δ a]
    refine (add_le_add r q).trans_eq ?_
    unfold harmonic
    rw [←card_erase_add_one a,sum_range_succ,Nat.cast_add,Nat.cast_one,mul_add]

theorem threshold {P : Finset I} {δ : I → ℝ}
    (nn : ∀ j ∈ P, 0 ≤ δ j) (unit : 1 ≤ ∑ j ∈ P, δ j) :
    ∃ t : ℝ, 0 < t ∧ (top P δ t).Nonempty ∧ 1 ≤ t * (top P δ t).card * (P.card.log2+2) := by
  have p : P.Nonempty := by
    by_contra e
    norm_num [not_nonempty_iff_eq_empty.mp e] at unit
  obtain ⟨i,hi,m⟩ := exists_max_image P (fun j => δ j * (top P δ (δ j)).card) p
  have u := nn i hi
  have h := unit.trans ((integrate P δ _ (mul_nonneg u (by positivity)) m).trans
    (mul_le_mul_of_nonneg_left (harmonic_le _) (mul_nonneg u (by positivity))))
  refine ⟨δ i,?_,⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩,h⟩
  exact lt_of_le_of_ne u (fun e => by rw [←e] at h; norm_num at h)
end Directed.Accepted
