import GraphRegularity.Words
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace GraphRegularity.Words
variable {k q : ℕ}

def center (x y : Fin q) : ℝ := 1 - if x=y then (q:ℝ) else 0

def stat (p : Word k q × Word k q) := ∑ i, center (p.1 i) (p.2 i)

theorem center_sum (x : Fin q) : ∑ y, center x y = 0 := by
  rw [show (∑ y, center x y) = ∑ y, (1 - if x = y then (q:ℝ) else 0) from rfl,
    sum_sub_distrib,Fintype.sum_ite_eq]
  simp

theorem center_sq (x : Fin q) : ∑ y, center x y ^ 2 = (q:ℝ) * (q-1:ℝ) := by
  have h (y) : center x y ^ 2 = 1 + if x=y then ((q:ℝ)^2-2*q) else 0 := by
    unfold center
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,Fintype.sum_ite_eq]
  simp
  ring

theorem covariance (x : Word k q) (i j : Fin k) :
    ∑ y : Word k q, center (x i) (y i) * center (x j) (y j) =
    if i = j then (Fintype.card (Word k q):ℝ) * (q-1:ℝ) else 0 := by
  let g (u l : Fin k) (b : Fin q) := if u = l then center (x u) b else 1
  have hh (u : Fin k) (y : Word k q) :
      ∏ l, g u l (y l) = center (x u) (y u) := Fintype.prod_ite_eq u _
  have he : (∑ y : Word k q, center (x i) (y i) * center (x j) (y j)) =
      ∏ l, ∑ b, g i l b * g j l b := by
    rw [Fintype.prod_sum (fun l b => g i l b * g j l b)]
    simp_rw [prod_mul_distrib,hh]
  rw [he]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    have ht (l : Fin k) : ∑ b, g i l b * g i l b =
        (q:ℝ) * (if i=l then (q:ℝ)-1 else 1) := by
      by_cases hl : i=l
      · simp only [g,hl,ite_true,← sq]
        exact center_sq _
      · simp [g,hl]
    simp_rw [ht]
    rw [prod_mul_distrib,Fintype.prod_ite_eq]
    simp [Word]
  · rw [ite_eq_right h]
    apply prod_eq_zero (mem_univ i)
    simp [g,Ne.symm h,center_sum]

theorem variance (k q : ℕ) :
    (∑ p : Word k q × Word k q, stat p ^ 2) =
    (Fintype.card (Word k q):ℝ)^2 * k * (q-1:ℝ) := by
  have ht (x : Word k q) :
      ∑ y : Word k q, stat (x,y) ^ 2 = k * ((Fintype.card (Word k q):ℝ) * (q-1:ℝ)) := by
    simp only [stat,sq,sum_mul_sum]
    rw [sum_comm]
    have hs (i : Fin k) :
        (∑ y : Word k q, ∑ j, center (x i) (y i) * center (x j) (y j)) =
        (Fintype.card (Word k q):ℝ) * (q-1:ℝ) := by
      rw [sum_comm]
      simp_rw [covariance]
      rw [Fintype.sum_ite_eq]
    simp_rw [hs]
    simp
  rw [Fintype.sum_prod_type]
  simp_rw [ht]
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem small_positive (a : Fin q) (hq : (2:ℝ) ≤ q) (i : Word k q)
    (h : 1 / ((q:ℝ) - 1)^2 < spectrum a i) : i = fun _ => a := by
  have hp : 0 < (q:ℝ)-1 := by linarith
  let u := 1 / ((q:ℝ)-1)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one hp).mpr (by linarith)
  let s := univ.filter (fun l => i l ≠ a)
  have he : spectrum a i = (-u)^s.card := by
    have hl (l : Fin k) : value a (i l) / ((q:ℝ)-1) = if i l ≠ a then -u else 1 := by
      by_cases hh : i l = a
      · simp [hh,value,hp.ne']
      · simp [hh,value,u,neg_div]
    rw [spectrum,show ((q:ℝ)-1)^k = ∏ _ : Fin k, ((q:ℝ)-1) by simp,← prod_div_distrib]
    simp_rw [hl]
    rw [prod_ite]
    simp [s]
  rw [he,show 1 / ((q:ℝ)-1)^2 = u^2 by simp [u]] at h
  change u^2 < (-u)^s.card at h
  by_contra hn
  have hs : 0 < s.card := by
    rw [card_pos]
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
    exact ⟨l, mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  by_cases ho : s.card = 1
  · rw [ho,pow_one] at h
    nlinarith
  have hx : |(-u)^s.card| ≤ u^2 := by
    rw [abs_pow,abs_neg,abs_of_pos hu]
    exact pow_le_pow_of_le_one hu.le hu' (by omega)
  exact (not_lt_of_ge ((le_abs_self _).trans hx)) h

theorem low_positive_rank (k : ℕ) (a : Fin q) (hq : (2:ℝ) ≤ q) :
    ∑ i : Word k q with 1 / ((q:ℝ) - 1)^2 < spectrum a i, spectrum a i ^ 2 ≤ 1 := by
  apply le_trans (b := ∑ i ∈ ({fun _ => a} : Finset (Word k q)), spectrum a i ^ 2)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_singleton.mpr (small_positive a hq i (mem_filter.mp hi).2)
    · exact fun _ _ _ => sq_nonneg _
  · have hp : 0 < ((q:ℝ)-1)^k := pow_pos (by linarith) _
    simp [spectrum,value,hp.ne']

end GraphRegularity.Words
