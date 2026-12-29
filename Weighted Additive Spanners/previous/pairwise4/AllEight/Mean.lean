import AllEight.Greedy
open Finset
namespace WA.Exec.Eight
variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}
local notation "n" => Fintype.card V

theorem core_mean (N : Network V) (hd : 0 < d) (hn : 0 < n)
    {μ : Law (Finset V)} (h : μ.avg (fun R => (#R:ℝ)) ≤ (d:ℝ)^2) :
    μ.avg (fun R => (#((Exec.solve N R).graph):ℝ)) ≤ 7*n*d := by
  let D : ℝ := 7*n*d
  have hp : 0 < D := by unfold D; positivity
  have point (R : Finset V) :
      (2*D)*(#((Exec.solve N R).graph):ℝ) ≤ (7*(n:ℝ))^2*#R + D^2 := by
    have ht : (#((Exec.solve N R).graph):ℝ)^2 ≤ (7*(n:ℝ))^2*#R := by
      exact_mod_cast charge_size N R
    linarith [sq_nonneg ((#((Exec.solve N R).graph):ℝ)-D)]
  have le := μ.mono point
  rw [μ.mul,μ.add,μ.mul,μ.const] at le
  have t := mul_le_mul_of_nonneg_left h (sq_nonneg (7*(n:ℝ)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*D)
  unfold D at *
  linarith

theorem trial_mean (N : Network V) (hn : 0 < n) (hd : 0 < d) (h : n ≤ d^3) :
    (bern V (reciprocal d hd)).avg (fun R => (#(trial N R) : ℝ)) ≤ 17/2*n*d := by
  let μ := bern V (reciprocal d hd)
  have mean := meanReciprocal hd (h.trans (pow_succ' d 2).le)
  rw [Nat.cast_pow] at mean
  have subset := core_mean N hd hn mean
  have star := Two.star_mean N hd
  have link := μ.const (n:ℝ)
  have le := add_le_add (add_le_add star link.le) subset
  rw [← Law.add,← Law.add] at le
  have cost : (n:ℝ) ≤ (n:ℝ)*d := by exact_mod_cast Nat.le_mul_of_pos_right n hd
  refine le_trans ?_ (le.trans ?_)
  exact μ.mono (fun R => by exact_mod_cast split_size N R)
  linarith

inductive Policy where
  | strict
  | reference

def coeff : Policy → ℕ
  | .strict => 9
  | .reference => 16

def limit (p : Policy) (V : Type) [Fintype V] :=
  coeff p * Fintype.card V * cube (Fintype.card V)

omit [LinearOrder V] in
theorem power_bound (p : Policy) (m : ℕ) (h : m ≤ limit p V) :
    m^3 ≤ (2*coeff p*n)^3*n := by
  apply (Nat.pow_le_pow_left h 3).trans
  unfold limit
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (cube_bounds n).2).trans (by apply le_of_eq; ring)

noncomputable section

def law (V : Type) [Fintype V] : Law (Finset V) :=
  bern V (reciprocal (max 1 (cube (Fintype.card V))) (by omega))

def rate : Policy → ℝ
  | .strict => 17/18
  | .reference => 17/32

theorem rejection (p : Policy) (N : Network V) :
    (law V).prob (fun R => limit p V < #(trial N R)) ≤ rate p := by
  by_cases hn : 0 < n
  · have hd := cube_pos hn
    have mean : (law V).avg (fun R => (#(trial N R):ℝ)) ≤ rate p * (limit p V:ℝ) := by
      unfold law
      simp only [max_eq_right (show 1 ≤ cube n from hd)]
      apply (trial_mean N hn hd (cube_bounds n).1).trans
      cases p <;> simp [rate,limit,coeff] <;> apply le_of_eq <;> ring
    have hpos : 0 < (limit p V:ℝ) := by cases p <;> unfold limit <;> simp [coeff] <;> positivity
    apply le_of_mul_le_mul_right _ hpos
    unfold Law.prob
    rw [← Law.scale]
    apply le_trans _ mean
    apply Law.mono
    intro R
    by_cases h : limit p V < #(trial N R)
    · rw [ind_yes h,one_mul]
      exact_mod_cast h.le
    rw [ind_no h,zero_mul]
    positivity
  have hz : n = 0 := by omega
  apply le_trans _ (show (0:ℝ) ≤ rate p by cases p <;> norm_num [rate])
  rw [← (law V).const 0]
  apply Law.mono
  intro R
  have h : ¬ limit p V < #(trial N R) := by
    have u := split_size N R
    have z : (univ : Finset V) = ∅ := card_eq_zero.mp (by simp [hz])
    have b := charge_size N R
    simp [hz] at b
    simp [Two.stars,Two.uncovered,z,hz,b] at u
    simp [u]
  exact (ind_no h).le

end
end WA.Exec.Eight
