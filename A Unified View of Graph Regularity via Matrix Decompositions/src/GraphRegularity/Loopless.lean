import GraphRegularity.NoLinear
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Cube
variable {k a m : ℕ}

def eraseLoops (A : Mat (V k)) : Mat (V k) := fun p => if p.1 = p.2 then 0 else A p

def simple (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Graph (V k) where
  node := fun _ => 1
  edge := eraseLoops (noise k t)
  positive _ := zero_lt_one
  nonneg p := by unfold eraseLoops; split; exact le_rfl; exact noise_nn ht ht' _
  symm p := by simp only [eraseLoops,Prod.fst_swap,Prod.snd_swap,
    (show noise k t p.swap = noise k t p from (graph k t ht ht').symm p),eq_comm]

theorem simple_eq (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (simple k t ht ht').adj = eraseLoops (noise k t) := by
  funext p
  simp [Graph.adj,full,simple]

theorem off_pos {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (x y : V k) (hne : x ≠ y) :
    0 < eraseLoops (noise k t) (x,y) := by
  simp only [eraseLoops,hne,ite_false,noise]
  apply prod_pos
  intro i _
  unfold kernel sgn
  split <;> split <;> linarith

theorem diag_sum (t : ℝ) :
    total (noise k t - eraseLoops (noise k t)) = N k * (1+t)^k := by
  have e (i : Fin k) (x : V k) : kernel t (x i) (x i) = 1+t := by
    unfold kernel sgn
    split <;> ring
  have h (x y : V k) : (noise k t - eraseLoops (noise k t)) (x,y) =
      if x = y then (1+t)^k else 0 := by
    by_cases h : x = y
    · subst y
      simp [eraseLoops,noise,e]
    simp [eraseLoops,h]
  rw [total,Fintype.sum_prod_type]
  simp only [h,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,N]

theorem diag_bound {t : ℝ} (ha : 2 ≤ (a:ℝ)) (ht0 : 0 ≤ t) (ht : t*(a:ℝ)^4 = 1)
    (hk : k = 4*a^8) :
    total (noise k t - eraseLoops (noise k t)) ≤ t*N k^2/2000 := by
  have h4 : (16:ℝ) ≤ (a:ℝ)^4 := by
    convert pow_le_pow_left₀ (by norm_num) ha 4 using 1
    norm_num
  have ht' : t ≤ 1/3 := by nlinarith
  have h8 : (a:ℝ)^8 ≤ (3/2:ℝ)^(2*a^8) := by
    have h := one_add_mul_le_pow (a := (1/2:ℝ)) (by norm_num) (2*a^8)
    push_cast at h
    rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at h
    linarith
  have h16 : (a:ℝ)^16 ≤ (3/2:ℝ)^k := by
    rw [show k = (2*a^8)*2 by rw [hk]; ring,pow_mul]
    convert pow_le_pow_left₀ (by positivity) h8 2 using 1
    ring
  have h12 : (2000:ℝ) ≤ (a:ℝ)^12 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ha 12)
  have hbig : 2000 ≤ t*(3/2:ℝ)^k := by
    apply h12.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left h16 ht0)
    linarith only [congrArg (fun u : ℝ => u*(a:ℝ)^12) ht]
  have hu : (1+t)^k * (3/2:ℝ)^k ≤ N k := by
    rw [n_eq,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hn := npos k
  rw [diag_sum]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ t*N k by positivity),
    mul_le_mul_of_nonneg_left hbig (show 0 ≤ N k*(1+t)^k by positivity)]

theorem mass_kept {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : total (noise k t - eraseLoops (noise k t)) ≤ t*N k^2/2000) :
    N k^2 ≤ 2 * total (eraseLoops (noise k t)) ∧ total (eraseLoops (noise k t)) ≤ N k^2 := by
  have he : total (noise k t - eraseLoops (noise k t)) =
      N k^2 - total (eraseLoops (noise k t)) := by
    rw [← noise_total t]
    simp only [total,Pi.sub_apply,sum_sub_distrib]
  have hn : 0 ≤ total (noise k t - eraseLoops (noise k t)) := by
    rw [diag_sum]
    have := npos k
    positivity
  constructor <;> linarith only [he,hn,hd,sq_nonneg (N k),
    mul_le_mul_of_nonneg_right ht1 (sq_nonneg (N k))]

theorem deleted_close {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd : total (noise k t - eraseLoops (noise k t)) ≤ t*N k^2/2000) :
    Close (noise k t) (eraseLoops (noise k t)) (t*N k^2/2000) := by
  intro C
  apply le_trans _ hd
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  have hp : 0 ≤ (noise k t - eraseLoops (noise k t)) p := by
    simp only [Pi.sub_apply,eraseLoops]
    split
    · simpa using noise_nn ht0 ht1 p
    · simp
  split
  · exact (abs_of_nonneg hp).le
  · simpa using hp

theorem loopless_pseudo {t : ℝ} (he : (k:ℝ)*t^2 = 4)
    (hm : N k^2 ≤ 2 * total (eraseLoops (noise k t))) (r : ℕ) :
    Pseudo (eraseLoops (noise k t)) (fun _ => 1) r
      (2 * Real.exp 2 * total (eraseLoops (noise k t))) := by
  let A := noise k t
  let d : V k → ℝ := fun _ => 1
  have hd : ∀ x, 0 < d x := fun _ => zero_lt_one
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
  have hnorm : ‖input (eraseLoops A) d‖ ≤ ‖input A d‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [frobenius _ hd,frobenius _ hd]
    apply sum_le_sum
    intro p _
    unfold eraseLoops
    split
    · simp [d,sq_nonneg]
    exact le_rfl
  apply pseudo_of_frobenius _ hd
  apply (mul_le_mul_of_nonneg_left hnorm (mass_nn hd)).trans
  have h1 : mass d * ‖input A d‖ ≤ Real.exp 2 * N k^2 := by
    rw [show mass d = N k by simp [mass,N,d]]
    exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (by ring)
  exact h1.trans ((mul_le_mul_of_nonneg_left hm (Real.exp_pos 2).le).trans_eq (by ring))

theorem loopless_barrier {t : ℝ} (ha : 2 ≤ (a:ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : t*(a:ℝ)^4 = 1) (hk : k = 4*a^8) (G : Graph (V k))
    (hc : Close (eraseLoops (noise k t)) G.adj (t*total (eraseLoops (noise k t))/2000))
    (hs : Positive.SignedExpansion G.edge (Fin m)) :
    (a:ℝ)^10 ≤ 1000 * (m:ℝ) := by
  have he : (k:ℝ)*t^2 = 4 := by
    rw [show (k:ℝ) = 4*(a:ℝ)^8 by simp [hk],
      show 4*(a:ℝ)^8*t^2 = 4*(t*(a:ℝ)^4)^2 by ring,ht]
    norm_num
  have hd := diag_bound ha ht0 ht hk
  have hm := (mass_kept ht0 ht1 hd).2
  apply barrier (by linarith : 1 ≤ (a:ℝ)) ht ht0 ht1 he G _ hs
  intro D
  have eq : rect (noise k t - G.adj) D =
      rect (noise k t - eraseLoops (noise k t)) D +
        rect (eraseLoops (noise k t) - G.adj) D := by
    simp only [rect_sub]
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (deleted_close ht0 ht1 hd D) (hc D)).trans
  linarith only [mul_le_mul_of_nonneg_left hm ht0]

end GraphRegularity.Cube
