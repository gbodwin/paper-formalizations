import Directed.Overlap
namespace Directed.Direct
open Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

omit [Fintype V] in
def incidence (s : I → Finset V) (v : V) : ℝ :=
  ∑ i, if v ∈ s i then 1 else 0

theorem count (s : I → Finset V) (f : V → ℝ) :
    ∑ i, ∑ v ∈ s i, f v = ∑ v, incidence s v * f v := by
  simp only [incidence,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=univ) (t:=univ)]
  simp only [sum_ite_mem,univ_inter]

variable [Nonempty I]
theorem lemma19_exact (p s : I → Finset V) (hs : ∀ i, s i ⊆ p i) :
    ∃ j, (∑ i, ((s i).card:ℝ))^2 ≤
      Fintype.card V * (Fintype.card I:ℝ) * ∑ v ∈ p j, incidence s v := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => ∑ v ∈ p i, incidence s v) univ_nonempty
  refine ⟨j,?_⟩
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) (incidence s)
  have h : ∑ v, incidence s v = ∑ i, ((s i).card:ℝ) := by
    simpa using (count s (fun _ => 1)).symm
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,h] at hcs
  rw [mul_assoc]
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [sq,← count]
  calc
    _ ≤ ∑ _ : I, ∑ v ∈ p j, incidence s v := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (hj i hi)
      exact sum_le_sum_of_subset_of_nonneg (hs i) fun v _ _ =>
        sum_nonneg fun _ _ => by split <;> norm_num
    _ = _ := by simp [nsmul_eq_mul]

theorem lemma19 (p s : I → Finset V) (hs : ∀ i, s i ⊆ p i)
    (size : ∀ i, 4 ≤ (p i).card) (cut : ∀ i, (s i).card = (p i).card / 4)
    (k : ℝ) (lower : ∀ i, k ≤ (p i).card) :
    ∃ j, k * (∑ i, ((p i).card:ℝ)) ≤
      49 * Fintype.card V * ∑ v ∈ p j, incidence s v := by
  obtain ⟨j,h⟩ := lemma19_exact p s hs
  refine ⟨j,?_⟩
  have lo : (Fintype.card I:ℝ) * k ≤ ∑ i, ((p i).card:ℝ) := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s:=univ) fun i _ => lower i)
  have hi : ∑ i, ((p i).card:ℝ) ≤ 7 * ∑ i, ((s i).card:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact_mod_cast (show (p i).card ≤ 7*(s i).card from by have := size i; rw [cut]; omega)
  have a : 0 ≤ ∑ i, ((p i).card:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by exact_mod_cast Fintype.card_pos)
  linarith only [mul_le_mul_of_nonneg_right lo a,pow_le_pow_left₀ a hi 2,h]

def chainPath (_ : Unit) : Finset (Fin 6) := {1,2,3,4}
def chainSuf (_ : Unit) : Finset (Fin 6) := {4}
theorem constant19 :
    (∀ i, chainSuf i ⊆ chainPath i ∧ (chainSuf i).card = (chainPath i).card / 4 ∧
      3+1 ≤ (chainPath i).card) ∧
    ∀ j, (6:ℝ) * (∑ v ∈ chainPath j, incidence chainSuf v) <
      3 * ∑ i, ((chainPath i).card:ℝ) := by
  constructor
  · decide
  intro j
  norm_num [chainPath,chainSuf,incidence]
end Directed.Direct
