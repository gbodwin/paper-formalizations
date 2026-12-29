import AllTwo.Stars
open Finset
namespace WA.Exec.Two

/-- Second-order bound used to leave room under the actual acceptance cap. -/
theorem miss_half (r : Rate) (m : ℕ) :
    (1-r.p)^m * (2*(m:ℝ)*r.p) ≤ 1 := by
  have base : 0 ≤ 1-r.p := sub_nonneg.mpr r.hi
  have strong (k : ℕ) : (1-r.p)^k * (1+(k:ℝ)*r.p/2)^2 ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_assoc,Nat.cast_succ]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg base _)
      let u : ℝ := 1+(k:ℝ)*r.p/2
      have hu : 1 ≤ u := by
        have hp := r.lo
        unfold u
        exact le_add_of_nonneg_right (by positivity)
      have hp := r.lo
      have step : (1-r.p)*(u+r.p/2)^2 ≤ u^2 := by
        have a := mul_nonneg hp (mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr hu))
        have b := mul_nonneg (sq_nonneg r.p) (show 0 ≤ u-1/4 by linarith)
        have c := mul_nonneg (sq_nonneg r.p) hp
        linarith
      rw [show 1+((k:ℝ)+1)*r.p/2 = u+r.p/2 by unfold u; ring]
      exact step
  apply le_trans _ (strong m)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg base _)
  linarith [sq_nonneg (1-(m:ℝ)*r.p/2)]

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}
local notation "n" => Fintype.card V

theorem star_mean (N : Network V) (hd : 0 < d) :
    (bern V (reciprocal d hd)).avg (fun R => (#(stars N R) : ℝ)) ≤ n*(d:ℝ)/2 := by
  let r := reciprocal d hd
  let f := fun x R => ind (Disjoint R (adj N x)) * (#(adj N x) : ℝ)
  have point (R : Finset V) : (#(stars N R) : ℝ) ≤ ∑ x, f x R := by
    have h : #(stars N R) ≤ ∑ x ∈ uncovered N univ R, #(adj N x) :=
      card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
    apply ((Nat.cast_le (α := ℝ)).mpr h).trans
    rw [Nat.cast_sum,uncovered,sum_filter]
    apply sum_le_sum
    intro x _
    by_cases t : Disjoint R (adj N x) <;> simp [f,ind,t]
  apply ((bern V r).mono point).trans
  rw [Law.summation _ univ f]
  calc
    _ ≤ ∑ _ : V, (d:ℝ)/2 := by
      apply sum_le_sum
      intro x _
      unfold f
      rw [Law.scale]
      change (bern V r).prob _ * _ ≤ _
      rw [avoid]
      apply le_of_mul_le_mul_right _ (show 0 < r.p from by unfold r reciprocal; simp; positivity)
      have eq : (d:ℝ)*r.p = 1 := mul_div_cancel₀ 1 (by positivity)
      linarith [miss_half r #(adj N x)]
    _ = _ := by simp; ring

/-- Expected size of the executable candidate, before any rejection. -/
theorem trial_mean (N : Network V) (hd : 0 < d) (h : n ≤ d^2) :
    (bern V (reciprocal d hd)).avg (fun R => (#(trial N R) : ℝ)) ≤
      3/4 * (2*(n:ℝ)*d) := by
  let μ := bern V (reciprocal d hd)
  rw [sq] at h
  have trees : μ.avg (fun R => (#(forest N R) : ℝ)) ≤ d*(n:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (meanReciprocal hd h) (Nat.cast_nonneg _))
    rw [← Law.scale]
    exact μ.mono (fun R => by exact_mod_cast (forest_spec N R).2.1)
  have hle := add_le_add (star_mean N hd) trees
  rw [← Law.add] at hle
  refine le_trans ?_ (hle.trans (show _ ≤ 3/4 * (2*(n:ℝ)*d) by apply le_of_eq; ring))
  exact μ.mono (fun R => by unfold trial; exact_mod_cast card_union_le (stars N R) (forest N R))

end WA.Exec.Two
