import WeakStep19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform

variable {V : Type} [Fintype V] [Nonempty V]

variable (G : Graph V) (α : ℝ) (find : Mat V → Cut V)

theorem weak_window (Y : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    {k : ℕ} (hk : 0 < k) :
    ∃ i < k, ‖proj Y d (grow G α find (walk G α find i)).f -
      proj Y d (walk G α find i).f‖ * Real.sqrt k ≤ ‖input Y d‖ := by
  let e := fun t => ‖proj Y d (walk G α find t).f‖^2
  have h : ∑ i ∈ range k, (e (i+1)-e i) ≤ ‖input Y d‖^2 := by
    rw [sum_range_sub]
    exact (sub_le_self _ (sq_nonneg _)).trans (contraction Y hd _)
  obtain ⟨i,hi,w⟩ := exists_le_of_sum_le
    (s := range k) (f := fun i => (e (i+1)-e i)*k)
    (g := fun _ => ‖input Y d‖^2) (nonempty_range_iff.mpr hk.ne') (by
      rw [← sum_mul,sum_const,card_range,nsmul_eq_mul,mul_comm (k:ℝ)]
      exact mul_le_mul_of_nonneg_right h (by positivity))
  refine ⟨i,mem_range.mp hi,le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),gap Y hd (ref G α find _)]
  exact w

def bestWeak (k : ℕ) (hk : 0 < k) :=
  ((range k).exists_min_image (fun i => singleAmount G α find (walk G α find i))
    (nonempty_range_iff.mpr hk.ne')).choose

def weakState (k : ℕ) (hk : 0 < k) :=
  walk G α find (bestWeak G α find k hk)

theorem weakState_bounds {k : ℕ} (hk : 0 < k) :
    bestWeak G α find k hk < k ∧
    Fintype.card (weakState G α find k hk).J ≤ 4^k := by
  have h := mem_range.mp ((range k).exists_min_image
    (fun i => singleAmount G α find (walk G α find i)) (nonempty_range_iff.mpr hk.ne')).choose_spec.1
  exact ⟨h,(parts G α find _).trans (Nat.pow_le_pow_right (by decide) h.le)⟩

theorem weak_found {η B : ℝ} (ha : 0 < α) (hu : (Fintype.card V:ℝ)*α ≤ η)
    {k : ℕ} (hk : 0 < k) (pr : ∃ d, Pseudo G.adj d k B)
    (cal : B ≤ Real.sqrt k * η) : singleAmount G α find (weakState G α find k hk) ≤ 17 * η := by
  have hp : ∀ i, 0 < observed G.adj α i := fun i =>
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => G.adj_nonneg _) ha
  obtain ⟨d,h⟩ := pr
  obtain ⟨j,hj,near⟩ := lemma10 _ hk h
  let W := approx (input G.adj d) (atom d) j
  let Y := Oracle.raw d W
  have eq : input Y d = W := by
    apply PiLp.ext
    intro p
    exact mul_div_cancel_right₀ _ (root_pos h.1 p).ne'
  have near' (D) : |rect (G.adj - Y) D| ≤ η := by
    unfold Y
    rw [Oracle.restore h.1]
    exact le_of_mul_le_mul_right ((near D).trans (cal.trans_eq (mul_comm _ _))) (by positivity)
  obtain ⟨i,hi,w⟩ := weak_window G α find Y h.1 hk
  let P := walk G α find i
  have norm : mass d * ‖input Y d‖ ≤ B := by
    rw [eq]
    exact (pseudo_mono _ h hj.le).2
  have pos : 0 < Real.sqrt k := by positivity
  have diff : mass d * ‖proj Y d (grow G α find P).f - proj Y d P.f‖ ≤ η := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc,mul_comm η]
    exact ((mul_le_mul_of_nonneg_left w (mass_nn h.1)).trans norm).trans cal
  apply ((range k).exists_min_image
    (fun i => singleAmount G α find (walk G α find i)) (nonempty_range_iff.mpr hk.ne')).choose_spec.2
      i (mem_range.mpr hi) |>.trans
  exact (inspection G α find P h.1 ha hp near').trans (by linarith only [hu,diff])

theorem uniform_weak {η B K : ℝ} (ha : 0 < α) (hu : (Fintype.card V:ℝ)*α ≤ η)
    {k : ℕ} (hk : 0 < k) (pr : ∃ d, Pseudo G.adj d k B)
    (cal : B ≤ Real.sqrt k * η) (hK : 0 ≤ K) (oracle : Oracle.Guarantee find K) :
    let P := weakState G α find k hk
    let H := G.coarse P.f (show ∀ i, 0 < observed G.adj α i from fun _ =>
      add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => G.adj_nonneg _) ha)
    Fintype.card P.J ≤ 4^k ∧ ConstantOn P.f H ∧
    ∀ C, |rect (G.adj - H.adj) C| ≤ K*(17 * η) := by
  intro P H
  refine ⟨(weakState_bounds G α find hk).2,coarse_constant _ _ _,fun C => ?_⟩
  exact (oracle (err G α P) C).trans
    (mul_le_mul_of_nonneg_left (weak_found G α find ha hu hk pr cal) hK)

end GraphRegularity.Uniform
