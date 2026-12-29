import VFTEmulators.LiveResult
namespace VFTEmulators.Law
open Finset Bet
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ}

structure Coin (D : ℕ) where
  p : Fin D → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

variable (μ : Coin D)

def weight (c : Bet.Tape I D) := ∏ i, μ.p (c i)
def prob (B : Finset (Bet.Tape I D)) := ∑ c ∈ B, weight μ c

omit [Fintype I] [DecidableEq I] in
theorem posProd {s : Finset I} {g : I → ℝ} (h : ∀ j ∈ s, 0 ≤ g j) : 0 ≤ ∏ j ∈ s, g j :=
  prod_induction g (fun x => 0 ≤ x) (fun _ _ => mul_nonneg) zero_le_one h


omit [DecidableEq I] in
theorem wp (c : Bet.Tape I D) : 0 ≤ weight μ c := posProd fun _ _ => μ.nn _

theorem total : prob μ (univ : Finset (Bet.Tape I D)) = 1 := by
  unfold prob weight
  rw [← Fintype.prod_sum (κ := fun _ : I => Fin D) (fun _ a => μ.p a)]
  simp [μ.total]

theorem integrate (g : Bet.Tape I D → ℝ) (i : I) :
    ∑ c : Bet.Tape I D, weight μ c * ∑ a, μ.p a * g (Function.update c i a) =
      ∑ c, weight μ c * g c := by
  let swap := fun p : Bet.Tape I D × Fin D => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive swap := by intro p; simp [swap]
  have h := Equiv.sum_comp (Equiv.ofBijective swap inv.bijective)
    (fun p : Bet.Tape I D × Fin D => weight μ p.1 * (μ.p p.2 * g p.1))
  simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul,μ.total,one_mul] at h
  rw [← h]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  change weight μ c * (μ.p a * g (Function.update c i a)) =
    weight μ (Function.update c i a) * (μ.p (c i) * g (Function.update c i a))
  have e : (∏ j ∈ univ.erase i, μ.p (Function.update c i a j)) =
      ∏ j ∈ univ.erase i, μ.p (c j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => μ.p (Function.update c i a j))
    (mem_univ i),e,Function.update_self]
  ring

def factor (A : Bet.Tape I D → Finset I) (w : Fin D → ℝ) (c : Bet.Tape I D) (i : I) :=
  if i ∈ A c then w (c i) else 1

theorem mean {t : I → ℕ} {A : Bet.Tape I D → Finset I} (pred : Predict t A)
    {w : Fin D → ℝ} (nn : ∀ a, 0 ≤ w a) (fair : ∑ a, μ.p a * w a ≤ 1)
    (S : Finset I) :
    ∑ c, weight μ c * ∏ j ∈ S, factor A w c j ≤ 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,last⟩ := S.exists_max_image t h
      refine le_trans ?_ (ih (S.erase i) (erase_ssubset hi))
      rw [← integrate μ (fun c => ∏ j ∈ S, factor A w c j) i]
      apply sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ (wp ..)
      let r := ∏ j ∈ S.erase i, factor A w c j
      have rn : 0 ≤ r := posProd fun j _ => by unfold factor; split; exact nn _; norm_num
      have eq (a : Fin D) : ∏ j ∈ S, factor A w (Function.update c i a) j =
          (if i ∈ A c then w a else 1) * r := by
        rw [← mul_prod_erase _ _ hi]
        congr 1
        · simp [factor,pred c i i a le_rfl]
        apply prod_congr rfl
        intro j hj
        obtain ⟨ne,mem⟩ := mem_erase.mp hj
        simp [factor,pred c j i a (last j mem),Function.update_of_ne ne]
      simp_rw [eq,← mul_assoc]
      rw [← sum_mul]
      apply mul_le_of_le_one_left rn
      by_cases m : i ∈ A c
      · simpa [m] using fair
      simp [m,μ.total]
    rw [not_nonempty_iff_eq_empty.mp h]
    simpa [prob] using (total (I := I) μ).le

theorem tail {t : I → ℕ} {A : Bet.Tape I D → Finset I} (pred : Predict t A)
    {w : Fin D → ℝ} (nn : ∀ a, 0 ≤ w a) (fair : ∑ a, μ.p a * w a ≤ 1)
    (r : ℕ) :
    2^r * prob μ (univ.filter fun c => (2:ℝ)^r ≤ ∏ i ∈ A c, w (c i)) ≤ 1 := by
  let B := univ.filter fun c => (2:ℝ)^r ≤ ∏ i ∈ A c, w (c i)
  have h : ∀ c ∈ B, weight μ c * (2:ℝ)^r ≤ weight μ c * ∏ j : I, factor A w c j := by
    intro c hc
    apply mul_le_mul_of_nonneg_left _ (wp ..)
    simpa [factor,← prod_filter] using (mem_filter.mp hc).2
  have e := (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ B)
    (fun c _ _ => mul_nonneg (wp ..) (posProd fun j _ => by unfold factor; split; exact nn _; norm_num))).trans
      (mean μ pred nn fair univ))
  rw [← sum_mul,mul_comm] at e
  exact e
end
end VFTEmulators.Law
