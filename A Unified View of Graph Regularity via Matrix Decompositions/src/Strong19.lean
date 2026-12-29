import Iter19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform
open Oracle
variable {V : Type} [Fintype V] [Nonempty V]

def roundsNeeded (k : ℕ) := tw (5*k+4)

theorem scales (k : ℕ) :
    ((tw (5*k):ℝ)^2) * Real.sqrt k ≤ Real.sqrt (roundsNeeded k) := by
  let q := tw (5*k)
  have hu : k ≤ q := (show k ≤ 5*k by omega).trans (tw_mono.id_le (5*k))
  have v : 5*q ≤ tw (5*k+3) := by
    have a := tw_double (5*k)
    have b := tw_double (5*k+1)
    have c := tw_double (5*k+2)
    change 2*tw (5*k+1) ≤ tw (5*k+2) at b
    change 2*tw (5*k+2) ≤ tw (5*k+3) at c
    unfold q
    omega
  have lim : q^4*k ≤ roundsNeeded k := by
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left
      (Nat.lt_two_pow_self (n := q)).le 4) (hu.trans Nat.lt_two_pow_self.le))
    rw [← pow_mul,← pow_add,roundsNeeded,tw]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← pow_mul]
  exact_mod_cast lim

variable (G : Graph V) (α : ℝ) (find : Mat V → Cut V)

theorem energy_window (Y : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    {k : ℕ} (hk : 0 < k) :
    ∃ i < k, ‖proj Y d (advance G α find (iterate G α find i)).f -
      proj Y d (iterate G α find i).f‖ * Real.sqrt k ≤ ‖input Y d‖ := by
  let e := fun t => ‖proj Y d (iterate G α find t).f‖^2
  have h : ∑ i ∈ range k, (e (i+1)-e i) ≤ ‖input Y d‖^2 := by
    rw [sum_range_sub]
    exact (sub_le_self _ (sq_nonneg _)).trans (contraction Y hd _)
  obtain ⟨i,hi,w⟩ := exists_le_of_sum_le
    (s := range k) (f := fun i => (e (i+1)-e i)*k)
    (g := fun _ => ‖input Y d‖^2) (nonempty_range_iff.mpr hk.ne') (by
      rw [← sum_mul,sum_const,card_range,nsmul_eq_mul,mul_comm (k:ℝ)]
      exact mul_le_mul_of_nonneg_right h (by positivity))
  refine ⟨i,mem_range.mp hi,le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),gap Y hd (refines G α find _)]
  exact w

def bestRound (k : ℕ) (hk : 0 < k) :=
  ((range k).exists_min_image (fun i => amount G α find (iterate G α find i))
    (nonempty_range_iff.mpr hk.ne')).choose

def chosen (k : ℕ) (hk : 0 < k) :=
  iterate G α find (bestRound G α find k hk)

theorem chosen_bounds {k : ℕ} (hk : 0 < k) :
    bestRound G α find k hk < k ∧
    Fintype.card (chosen G α find k hk).J ≤ min (tw (5*k)) (Fintype.card V) := by
  have h := mem_range.mp ((range k).exists_min_image
    (fun i => amount G α find (iterate G α find i)) (nonempty_range_iff.mpr hk.ne')).choose_spec.1
  exact ⟨h,le_min ((width G α find _).trans
    (tw_mono.monotone (Nat.mul_le_mul_left 5 h.le))) (count _ _ _ _)⟩

theorem reached {η B : ℝ} (he : 0 < η) (ha : 0 < α) (hu : (Fintype.card V:ℝ)*α ≤ η)
    {k : ℕ} (hk : 0 < k) (pr : ∃ d, Pseudo G.adj d (roundsNeeded k) B)
    (cal : B ≤ Real.sqrt k * η) : amount G α find (chosen G α find k hk) ≤ 11 * η := by
  have hp : ∀ i, 0 < observed G.adj α i := fun i =>
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => G.adj_nonneg _) ha
  obtain ⟨d,h⟩ := pr
  have hs : 0 < roundsNeeded k := (show 0 < tw 0 by decide).trans_le
    (tw_mono.monotone (Nat.zero_le _))
  obtain ⟨j,hj,near⟩ := lemma10 _ hs h
  let W := approx (input G.adj d) (atom d) j
  let Y := raw d W
  have eq : input Y d = W := by
    apply PiLp.ext
    intro p
    exact mul_div_cancel_right₀ _ (root_pos h.1 p).ne'
  have near' (D) : |rect (G.adj - Y) D| ≤ B / Real.sqrt (roundsNeeded k) := by
    unfold Y
    rw [restore h.1]
    exact (le_div_iff₀ (by positivity)).mpr (near D)
  obtain ⟨i,hi,w⟩ := energy_window G α find Y h.1 hk
  let P := iterate G α find i
  have norm : mass d * ‖input Y d‖ ≤ B := by
    rw [eq]
    exact (pseudo_mono _ h hj.le).2
  have pos : 0 < Real.sqrt k := by positivity
  have diff : mass d * ‖proj Y d (advance G α find P).f - proj Y d P.f‖ ≤ η := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc,mul_comm η]
    exact ((mul_le_mul_of_nonneg_left w (mass_nn h.1)).trans norm).trans cal
  have size : Fintype.card P.J ≤ tw (5*k) :=
    (width G α find i).trans (tw_mono.monotone (Nat.mul_le_mul_left _ hi.le))
  have term : (Fintype.card P.J:ℝ)^2 * (B / Real.sqrt (roundsNeeded k)) ≤ η := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (Fintype.card P.J:ℝ)^2 * (Real.sqrt k * η) :=
        mul_le_mul_of_nonneg_left cal (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc,mul_comm η]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (show (Fintype.card P.J:ℝ) ≤ tw (5*k) by exact_mod_cast size) 2)
          pos.le).trans (scales k)) he.le
  apply ((range k).exists_min_image
    (fun i => amount G α find (iterate G α find i)) (nonempty_range_iff.mpr hk.ne')).choose_spec.2
      i (mem_range.mpr hi) |>.trans
  exact (seen G α find P h.1 ha hp near').trans (by linarith only [term,hu,diff])

theorem uniform_strong {η B K : ℝ} (he : 0 < η) (ha : 0 < α) (hu : (Fintype.card V:ℝ)*α ≤ η)
    {k : ℕ} (hk : 0 < k) (pr : ∃ d, Pseudo G.adj d (roundsNeeded k) B)
    (cal : B ≤ Real.sqrt k * η) (hK : 0 ≤ K) (oracle : Guarantee find K) :
    let P := chosen G α find k hk
    let H := G.coarse P.f (show ∀ i, 0 < observed G.adj α i from fun _ =>
      add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => G.adj_nonneg _) ha)
    Fintype.card P.J ≤ min (tw (5*k)) (Fintype.card V) ∧ ConstantOn P.f H ∧
    ∀ C, Within P.f C → tests (G.adj - H.adj) C ≤ K*(11 * η) := by
  intro P H
  refine ⟨(chosen_bounds G α find hk).2,coarse_constant _ _ _,fun C hc => ?_⟩
  exact (compete (err G α P) hc oracle).trans
    (mul_le_mul_of_nonneg_left (reached G α find he ha hu hk pr cal) hK)

end GraphRegularity.Uniform
