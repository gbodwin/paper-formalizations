import GraphRegularity.Chaos
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Cube
variable {k : ℕ}

def kernel (t : ℝ) (a b : Bool) := 1 + t * sgn a * sgn b
def noise (k : ℕ) (t : ℝ) : Mat (V k) :=
  fun p => ∏ i, kernel t (p.1 i) (p.2 i)
theorem noise_nn {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (p : V k × V k) :
    0 ≤ noise k t p := by
  apply prod_nonneg
  intro i _
  unfold kernel sgn
  split <;> split <;> linarith

def graph (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Graph (V k) where
  node := fun _ => 1
  edge := noise k t
  positive _ := zero_lt_one
  nonneg := noise_nn ht ht'
  symm p := by
    apply prod_congr rfl
    intro i _
    simp only [kernel,Prod.fst_swap,Prod.snd_swap]
    ring

theorem graph_eq (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (graph k t ht ht').adj = noise k t := by
  funext p
  simp [Graph.adj, full,graph]

theorem n_eq : N k = (2:ℝ)^k := by simp [N,V]

theorem noise_deg (t : ℝ) (x : V k) :
    ∑ y, noise k t (x,y) = N k := by
  have h (i : Fin k) : ∑ j, kernel t (x i) j = 2 := by
    simp [kernel,sgn]
    ring
  unfold noise
  rw [← Fintype.prod_sum (fun i b => kernel t (x i) b)]
  simp only [h,prod_const,card_univ,Fintype.card_fin,n_eq]

theorem noise_total (t : ℝ) : total (noise k t) = N k ^ 2 := by
  rw [total,Fintype.sum_prod_type]
  simp_rw [noise_deg]
  rw [sum_const,card_univ,nsmul_eq_mul,sq]
  rfl

theorem noise_sq (t : ℝ) (x : V k) :
    ∑ y, noise k t (x,y)^2 = N k * (1+t^2)^k := by
  have h (i : Fin k) : ∑ j, kernel t (x i) j ^ 2 = 2 * (1+t^2) := by
    cases e : x i <;> simp [kernel,sgn] <;> ring
  unfold noise
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (fun i b => kernel t (x i) b ^ 2)]
  simp only [h,prod_const,card_univ,Fintype.card_fin,n_eq,mul_pow]

theorem noise_pseudo {t : ℝ} (he : (k:ℝ)*t^2 = 4) (r : ℕ) :
    Pseudo (noise k t) (fun _ => 1) r (Real.exp 2 * total (noise k t)) := by
  have hn := npos k
  have h : ‖input (noise k t) (fun _ => 1)‖ ≤ N k * Real.exp 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [frobenius _ (fun _ => zero_lt_one),Fintype.sum_prod_type]
    simp only [one_mul,div_one,noise_sq,sum_const,card_univ,nsmul_eq_mul]
    change N k * (N k * (1+t^2)^k) ≤ _
    have hp : (1+t^2)^k ≤ Real.exp 2 ^ 2 := by
      have h0 := pow_le_pow_left₀ (show 0 ≤ t^2 + 1 by positivity) (Real.add_one_le_exp (t^2)) k
      rw [← Real.exp_nat_mul,he,add_comm] at h0
      rw [sq (Real.exp 2),← Real.exp_add,show (2:ℝ)+2=4 by norm_num]
      exact h0
    rw [mul_pow,sq (N k),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hn.le) hn.le
  apply pseudo_of_frobenius _ (fun _ => zero_lt_one)
  rw [noise_total,show mass (fun _ : V k => (1:ℝ)) = N k by simp [mass,N]]
  exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (by ring)

def mult (i l : Fin k) (v : Bool) := if i = l then sgn v else 1
theorem prod_mult (i : Fin k) (x : V k) : ∏ l, mult i l (x l) = bit i x := by
  simp [mult,prod_ite_eq,bit]

theorem noise_bit (t : ℝ) (x : V k) (i : Fin k) :
    ∑ y, noise k t (x,y) * bit i y = N k * (t * bit i x) := by
  have h (l : Fin k) :
      ∑ v, kernel t (x l) v * mult i l v = 2 * (if i = l then t * bit l x else 1) := by
    by_cases hl : i = l <;> simp [kernel,mult,bit,hl,sgn] <;> (split <;> ring)
  simp only [noise,← prod_mult i,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l v => kernel t (x l) v * mult i l v)]
  simp only [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_ite_eq,mem_univ,ite_true,n_eq,prod_mult]

theorem noise_pair (t : ℝ) (x : V k) (u : Idx k) :
    ∑ y, noise k t (x,y) * pair u y = N k * t^2 * pair u x := by
  obtain ⟨i,j⟩ := u
  by_cases hij : i = j
  · simp [pair,hij]
  have h (l : Fin k) :
      ∑ v, kernel t (x l) v * (mult i l v * mult j l v) =
      2 * ((if i = l then t * bit l x else 1) * (if j = l then t * bit l x else 1)) := by
    by_cases hi : i = l
    · subst l
      simp [kernel,mult,bit,Ne.symm hij,sgn]
      split <;> ring
    by_cases hj : j = l <;> simp [kernel,mult,bit,hi,hj,sgn] <;> (split <;> ring)
  simp only [noise,pair,hij,ite_false,← prod_mult i,← prod_mult j,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l v => kernel t (x l) v * (mult i l v * mult j l v))]
  simp only [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_ite_eq,mem_univ,ite_true,n_eq,prod_mult]
  ring

theorem noise_test (t : ℝ) (x : V k) (b : Vec (Idx k)) :
    ∑ y, noise k t (x,y) * test b y = N k * t^2 * test b x := by
  simp only [test,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (noise k t _) (b i),← mul_sum,noise_pair]
  ring

end GraphRegularity.Cube
