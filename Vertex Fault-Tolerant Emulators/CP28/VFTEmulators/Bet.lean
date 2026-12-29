import VFTEmulators.Counters
import Mathlib.Algebra.Order.Field.Rat
namespace VFTEmulators.Bet
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ}
abbrev Tape (I : Type) (D : ℕ) := I → Fin D

def Predict (t : I → ℕ) (A : Tape I D → Finset I) :=
  ∀ c i j a, t i ≤ t j → (i ∈ A (Function.update c j a) ↔ i ∈ A c)

def Value (A : Tape I D → Finset I) (w : Fin D → ℚ) (c : Tape I D) (i : I) :=
  if i ∈ A c then w (c i) else 1

theorem exchange (g : Tape I D → ℚ) (i : I) :
    ∑ c : Tape I D, ∑ a, g (Function.update c i a) = D * ∑ c, g c := by
  let swap := fun p : Tape I D × Fin D => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive swap := by intro p; simp [swap]
  have h := Equiv.sum_comp (Equiv.ofBijective swap inv.bijective)
    (fun p : Tape I D × Fin D => g p.1)
  change ∑ p : Tape I D × Fin D, g (Function.update p.1 i p.2) = _ at h
  simpa [Fintype.sum_prod_type,mul_sum] using h

omit [Fintype I] [DecidableEq I] in
theorem pn {s : Finset I} {g : I → ℚ} (h : ∀ j ∈ s, 0 ≤ g j) : 0 ≤ ∏ j ∈ s, g j :=
  prod_induction g (fun x => 0 ≤ x) (fun _ _ => mul_nonneg) zero_le_one h

theorem mean {t : I → ℕ} {A : Tape I D → Finset I} (pred : Predict t A)
    (pos : 0 < D) {w : Fin D → ℚ} (nn : ∀ a, 0 ≤ w a) (fair : ∑ a, w a ≤ D)
    (S : Finset I) :
    ∑ c, ∏ j ∈ S, Value A w c j ≤ (Fintype.card (Tape I D) : ℚ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,last⟩ := S.exists_max_image t h
      refine le_trans ?_ (ih (S.erase i) (erase_ssubset hi))
      apply le_of_mul_le_mul_left _ (show (0:ℚ) < D by positivity)
      rw [← exchange (fun c => ∏ j ∈ S, Value A w c j) i,mul_sum]
      apply sum_le_sum
      intro c _
      let r := ∏ j ∈ S.erase i, Value A w c j
      have rn : 0 ≤ r := pn fun j _ => by unfold Value; split; exact nn _; norm_num
      have eq (a : Fin D) : ∏ j ∈ S, Value A w (Function.update c i a) j =
          (if i ∈ A c then w a else 1) * r := by
        rw [← mul_prod_erase _ _ hi]
        congr 1
        · simp [Value,pred c i i a le_rfl]
        apply prod_congr rfl
        intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        simp [Value,pred c j i a (last j mem),Function.update_of_ne ne]
      simp_rw [eq]
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ rn
      rw [sum_ite_irrel]
      split
      · exact fair
      simp
    simp [not_nonempty_iff_eq_empty.mp h]

theorem tail {t : I → ℕ} {A : Tape I D → Finset I} (pred : Predict t A)
    (pos : 0 < D) {w : Fin D → ℚ} (nn : ∀ a, 0 ≤ w a) (fair : ∑ a, w a ≤ D)
    (r : ℕ) :
    2^r * (univ.filter fun c => (2:ℚ)^r ≤ ∏ i ∈ A c, w (c i)).card ≤ Fintype.card (Tape I D) := by
  let B := univ.filter fun c => (2:ℚ)^r ≤ ∏ i ∈ A c, w (c i)
  have h : ∀ c ∈ B, (2:ℚ)^r ≤ ∏ j : I, Value A w c j := by
    intro c hc
    simpa [Value,← prod_filter] using (mem_filter.mp hc).2
  have e := (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun c _ _ => pn fun j _ => by unfold Value; split; exact nn _; norm_num)).trans
      (mean pred pos nn fair univ))
  rw [sum_const,nsmul_eq_mul,mul_comm] at e
  change 2^r * B.card ≤ _
  exact_mod_cast e

end
end VFTEmulators.Bet
