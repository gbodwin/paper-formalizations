import Quadratic
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic.Quad
open Learn
variable {V : Type} [Fintype V] [Nonempty V]

theorem regret (a : (V → ℝ) → V → ℝ) (f : ℕ → V → ℝ)
    {N : ℝ} (hn : 0 ≤ N) (T : ℕ)
    (hf : ∀ t < T, Prob (f t))
    (ha : ∀ t < T, ∀ i, a (play (run a t)) i = (⌊N*f t i⌋₊:ℝ)) :
    Learn.energy (run a T) ≤ T * (Fintype.card V * (N+1)^2) ∧
    ∀ i, N * ((∑ t ∈ range T, f t i) - ∑ t ∈ range T, ev (play (run a t)) (f t)) -
      2*T ≤ run a T i := by
  induction T with
  | zero => simp [Learn.energy,run_zero]
  | succ t ih =>
    have g := ih (fun s hs => hf s (by omega)) (fun s hs => ha s (by omega))
    have p := hf t (by omega)
    have e := ha t (by omega)
    have z := play_prob (run_nn a t)
    have ub (i) : a (play (run a t)) i ≤ N * f t i := by
      rw [e]; exact Nat.floor_le (mul_nonneg hn (p.1 i))
    have b (i) : 0 ≤ a (play (run a t)) i ∧ a (play (run a t)) i ≤ N+1-1 := by
      refine ⟨by rw [e]; positivity, (ub i).trans ?_⟩
      rw [add_sub_cancel_right]
      exact mul_le_of_le_one_right hn ((single_le_sum (f := f t) (fun j _ => p.1 j)
        (mem_univ i)).trans_eq p.2)
    have ce := Nat.ceil_lt_add_one (range_ev z b).1
    have upper : ev (play (run a t)) (a (play (run a t))) ≤ N * ev (play (run a t)) (f t) := by
      rw [ev,ev,mul_sum]
      exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (ub i) (z.1 i)).trans_eq
        (mul_left_comm _ _ _)
    rw [run_step,Nat.cast_succ]
    refine ⟨by linarith only [g.1,energy_step (run_nn a t) b],fun i => ?_⟩
    rw [sum_range_succ,sum_range_succ,update]
    apply le_max_of_le_right
    have low : N*f t i < a (play (run a t)) i + 1 := by rw [e]; exact Nat.lt_floor_add_one _
    linarith only [low,upper,ce,g.2 i]

theorem cumulative (a : (V → ℝ) → V → ℝ) (f : ℕ → V → ℝ)
    {N : ℝ} (hn : 0 ≤ N) (T : ℕ)
    (ht : (Fintype.card V:ℝ) * (N+1)^2 < T)
    (hf : ∀ t < T, Prob (f t))
    (ha : ∀ t < T, ∀ i, a (play (run a t)) i = (⌊N*f t i⌋₊:ℝ)) (i : V) :
    N * ((∑ t ∈ range T, f t i) - ∑ t ∈ range T, ev (play (run a t)) (f t)) ≤ 3*T := by
  obtain ⟨e,g⟩ := regret a f hn T hf ha
  have le : run a T i ^ 2 ≤ (T:ℝ)^2 := by
    rw [pow_two (T:ℝ)]
    exact (single_le_sum (f := fun k => run a T k ^ 2) (fun k _ => sq_nonneg _) (mem_univ i)).trans
      (e.trans (mul_le_mul_of_nonneg_left ht.le (by positivity)))
  linarith only [g i,le_of_sq_le_sq le (Nat.cast_nonneg T)]

variable {M : Mat V} {P : ℝ} {j : ℕ} {p : V → ℝ} {x : X V}
omit [Nonempty V] in
theorem failure (h : check M P j p = some x) :
    0 < mass (sq x) ∧ Prob (dist x) ∧
    P*(j*ev p (dist x) + 1/(Fintype.card V:ℝ)) < cross M x / mass (sq x) := by
  have bad := Pivot.Form.witness_correct (form M (scaled P j p))
  unfold check at h
  rw [h] at bad
  change (form M (scaled P j p)).q x < 0 at bad
  rw [form_eq,sub_neg] at bad
  have sn (i) : 0 ≤ sq x i := by unfold sq; positivity
  have pos : 0 < mass (sq x) := by
    by_contra! h0
    have z := (sum_nonneg (s := univ) (fun i _ => sn i)).antisymm h0
    have ez (i) := (sum_eq_zero_iff_of_nonneg (fun i _ => sn i)).mp z.symm i (mem_univ i)
    have ex : x = 0 := by
      funext ⟨b,i⟩
      have he := ez i
      unfold sq at he
      cases b <;> simp only [Pi.zero_apply] <;>
        nlinarith [sq_nonneg (x (true,i)),sq_nonneg (x (false,i))]
    subst x; simp [sq,cross] at bad
  refine ⟨pos,norm_prob sn pos,?_⟩
  apply lt_of_eq_of_lt _ ((div_lt_div_iff_of_pos_right pos).mpr bad)
  unfold scaled unif ev
  simp only [mul_add,add_mul,sum_add_distrib,← mul_sum,mul_assoc]
  simp only [dist,← mul_div_assoc,← sum_div]
  change _ = (_ + _ * (_ * mass (sq x))) / _
  field_simp

end GraphRegularity.Algorithmic.Quad
