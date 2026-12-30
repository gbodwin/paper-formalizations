import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Appendix A.4, Lemma 34, Case 1 and the boxed remark on printed pages 31–32.
Here z abbreviates ℓd. Keep z separate until the three moments are assembled.
All comparisons here concern the displayed bounding functions, without big-O constants. -/

namespace OnlineReachabilityPreservers.OffBaseRemark
noncomputable section

def cut (h b : ℝ) : ℝ := h ^ ((1-b)/b)
def cap (z h x : ℝ) : ℝ := z*h/x
def tail (z h b x : ℝ) : ℝ := z*h^2/x^(1/(1-b))

variable {z h x y b t : ℝ}

/-- Both occurrences of the printed threshold identity fail strictly for h > 1.
Indeed this holds on the entire range x ≥ 1, including the stated cut. -/
theorem printed_error (hz : 0 < z) (hh : 1 < h) (hb : 1/2 < b) (hx : 1 ≤ x) :
    cap z h x < z*h^2/x^((1-b)/b) := by
  have hp : 0 < h := by linarith
  have bp : 0 < b := by linarith
  have xp : 0 < x := by linarith
  have le : x^((1-b)/b) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx ((div_le_iff₀ bp).mpr (by linarith) :
      (1-b)/b ≤ 1)).trans_eq (Real.rpow_one x)
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos xp _) le)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith) hz) xp

theorem printed_error_at_cut (hz : 0 < z) (hh : 1 < h) (hb : 1/2 < b) (hb' : b < 1) :
    cap z h (cut h b) < z*h^2/(cut h b)^((1-b)/b) :=
  printed_error hz hh hb (Real.one_le_rpow hh.le
    (div_nonneg (by linarith) (by linarith)))

/-- The exponent from Case 2 gives the exact claimed location. -/
theorem meet (z : ℝ) (hh : 0 < h) (hb : 0 < b) (hb' : b < 1) :
    cap z h (cut h b) = tail z h b (cut h b) := by
  have hden : 0 < 1-b := by linarith
  have hc : 0 < cut h b := Real.rpow_pos_of_pos hh _
  have split : (cut h b)^(1/(1-b)) = cut h b*h := by
    unfold cut
    rw [← Real.rpow_mul hh.le, show (1-b)/b*(1/(1-b)) = (1-b)/b+1 by
      field_simp
      ring, Real.rpow_add hh, Real.rpow_one]
  unfold cap tail
  rw [split]
  field_simp

/-- Consequently the two moment majorants agree for every exponent, including
1, 3/2 and 1/b. No independence of sampled vertices is required. -/
theorem moments_meet (hz : 0 < z) (hh : 0 < h) (hb : 0 < b) (hb' : b < 1) (t : ℝ) :
    cap z h (cut h b)^t = tail z h b (cut h b) * cap z h (cut h b)^(t-1) := by
  have hc : 0 < cut h b := Real.rpow_pos_of_pos hh _
  have hp : 0 < cap z h (cut h b) := by unfold cap; positivity
  rw [← meet z hh hb hb', mul_comm, ← Real.rpow_add_one hp.ne', sub_add_cancel]

/-- The weighted moment in Case 1, with the positive coefficient omitted. -/
def left (z h t x : ℝ) := (z*h)^t * x^(2-t)

/-- The weighted moment in Case 2. -/
def right (z h b t x : ℝ) := z^t * h^(t+1) * x^(2-t-b/(1-b))

theorem left_eq (hz : 0 < z) (hh : 0 < h) (hx : 0 < x) (t : ℝ) :
    left z h t x = x^2 * cap z h x^t := by
  unfold left cap
  rw [Real.rpow_sub hx, Real.rpow_two, Real.div_rpow (by positivity) hx.le]
  ring

theorem right_eq (hz : 0 < z) (hh : 0 < h) (hx : 0 < x) (hb' : b < 1) (t : ℝ) :
    right z h b t x = x^2 * (tail z h b x * cap z h x^(t-1)) := by
  have hden : 0 < 1-b := by linarith
  have e : 2-t-b/(1-b) = 2-(1/(1-b)+(t-1)) := by field_simp; ring
  unfold right tail cap
  rw [e, Real.rpow_sub hx, Real.rpow_two, Real.rpow_add hx,
    Real.div_rpow (by positivity) hx.le, Real.mul_rpow hz.le hh.le,
    Real.rpow_sub hz, Real.rpow_one, Real.rpow_sub hh, Real.rpow_one,
    Real.rpow_add hh, Real.rpow_one]
  field_simp

theorem left_increasing (hz : 0 < z) (hh : 0 < h) (ht : t < 2)
    (hx : 0 < x) (hxy : x < y) : left z h t x < left z h t y :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr ht))
    (Real.rpow_pos_of_pos (mul_pos hz hh) _)

theorem right_decreasing (hz : 0 < z) (hh : 0 < h) (hb : 1/2 < b) (hb' : b < 1)
    (ht : 1 ≤ t) (hx : 0 < x) (hxy : x < y) : right z h b t y < right z h b t x := by
  have hr : 1 < b/(1-b) := (lt_div_iff₀ (by linarith : 0 < 1-b)).mpr (by linarith)
  have hn : 2-t-b/(1-b) < 0 := by linarith
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx hxy hn)
    (mul_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hh _))

def combine (ℓ d a b : ℝ) (f : ℝ → ℝ) :=
  (ℓ+d)*f 1 + f (3/2)*d^((3-4*a)/(2-2*a)) + f (1/b)*d^(2-1/b)

def f₁ (ℓ d h a b x : ℝ) := combine ℓ d a b (fun u => left (ℓ*d) h u x)
def f₂ (ℓ d h a b x : ℝ) := combine ℓ d a b (fun u => right (ℓ*d) h b u x)

/-- The three powers of x in the second displayed function, in printed order. -/
theorem right_exponents (hb : 0 < b) (hb' : b < 1) :
    2-1-b/(1-b) = -(2*b-1)/(1-b) ∧
    2-3/2-b/(1-b) = -(3*b-1)/(2*(1-b)) ∧
    2-1/b-b/(1-b) = -(3*b^2-3*b+1)/(b*(1-b)) := by
  have hp : 0 < 1-b := by linarith
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

variable {ℓ d : ℝ}

private theorem combine_lt (hl : 0 < ℓ) (hd : 0 < d) (a : ℝ)
    (hb : 1/2 < b) (hb' : b < 1) {f g : ℝ → ℝ}
    (p : ∀ u : ℝ, 1 ≤ u → u < 2 → f u < g u) :
    combine ℓ d a b f < combine ℓ d a b g := by
  have bp : 0 < b := by linarith
  have h1 : 1 ≤ 1/b := (le_div_iff₀ bp).mpr (by linarith)
  have h2 : 1/b < 2 := (div_lt_iff₀ bp).mpr (by linarith)
  exact add_lt_add (add_lt_add (mul_lt_mul_of_pos_left (p 1 le_rfl (by norm_num))
    (add_pos hl hd)) (mul_lt_mul_of_pos_right (p (3/2) (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos hd _))) (mul_lt_mul_of_pos_right (p _ h1 h2)
    (Real.rpow_pos_of_pos hd _))

/-- The boxed monotonicity assertions and the common value, with a continuous
threshold. The threshold itself need not be an available dyadic index. -/
theorem remark (hl : 0 < ℓ) (hd : 0 < d) (hh : 0 < h) (a : ℝ)
    (hb : 1/2 < b) (hb' : b < 1) :
    StrictMonoOn (f₁ ℓ d h a b) (Set.Ioi 0) ∧
    StrictAntiOn (f₂ ℓ d h a b) (Set.Ioi 0) ∧
    f₁ ℓ d h a b (cut h b) = f₂ ℓ d h a b (cut h b) := by
  have hz := mul_pos hl hd
  have bp : 0 < b := by linarith
  have hc : 0 < cut h b := Real.rpow_pos_of_pos hh _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y _ hxy
    exact combine_lt hl hd a hb hb' (fun _ _ ht => left_increasing hz hh ht hx hxy)
  · intro x hx y _ hxy
    exact combine_lt hl hd a hb hb' (fun _ ht _ => right_decreasing hz hh hb hb' ht hx hxy)
  · unfold f₁ f₂
    apply congrArg (combine ℓ d a b)
    funext t
    rw [left_eq hz hh hc, right_eq hz hh hc hb', moments_meet hz hh bp hb']

private theorem combine_le (hl : 0 < ℓ) (hd : 0 < d) (a : ℝ)
    (hb : 1/2 < b) (hb' : b < 1) {f g : ℝ → ℝ} {K : ℝ}
    (p : ∀ u : ℝ, 1 ≤ u → u < 2 → f u ≤ K * g u) :
    combine ℓ d a b f ≤ K * combine ℓ d a b g := by
  have bp : 0 < b := by linarith
  have h1 : 1 ≤ 1/b := (le_div_iff₀ bp).mpr (by linarith)
  have h2 : 1/b < 2 := (div_lt_iff₀ bp).mpr (by linarith)
  unfold combine
  calc
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (p 1 le_rfl (by norm_num))
      (add_pos hl hd).le) (mul_le_mul_of_nonneg_right (p (3/2) (by norm_num) (by norm_num))
      (Real.rpow_pos_of_pos hd _).le)) (mul_le_mul_of_nonneg_right (p _ h1 h2)
      (Real.rpow_pos_of_pos hd _).le)
    _ = _ := by ring

/-- Case boundaries are stated using O and Ω. These inequalities also allow
a constant factor of slack in the position of each boundary. -/
theorem scaled_bounds (hl : 0 < ℓ) (hd : 0 < d) (hh : 0 < h) (a : ℝ)
    (hb : 1/2 < b) (hb' : b ≤ 3/4) (hx : 0 < x) {C : ℝ} (hC : 1 ≤ C) :
    let X := cut h b
    (x ≤ C * X → f₁ ℓ d h a b x ≤ C * f₁ ℓ d h a b X) ∧
    (X / C ≤ x → f₂ ℓ d h a b x ≤ C^3 * f₁ ℓ d h a b X) := by
  have bp : b < 1 := by linarith
  have cp : 0 < C := by linarith
  have hc : 0 < cut h b := Real.rpow_pos_of_pos hh _
  obtain ⟨inc, dec, eq⟩ := remark hl hd hh a hb bp
  dsimp only
  constructor
  · intro bound
    apply (inc.monotoneOn hx (mul_pos cp hc) bound).trans
    apply combine_le hl hd a hb bp
    intro u hu hu'
    have hp : C^(2-u) ≤ C :=
      (Real.rpow_le_rpow_of_exponent_le hC (show 2-u ≤ 1 by linarith)).trans_eq
        (Real.rpow_one C)
    unfold left
    rw [Real.mul_rpow cp.le hc.le, ← mul_assoc, mul_comm _ (C^_), mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  · intro bound
    rw [eq]
    apply (dec.antitoneOn (div_pos hc cp) hx bound).trans
    apply combine_le hl hd a hb bp
    intro u _ hu
    have ratio : b/(1-b) ≤ 3 := (div_le_iff₀ (by linarith : 0 < 1-b)).mpr (by linarith)
    let r := 2-u-b/(1-b)
    have hp : C^(-r) ≤ C^3 := by
      calc
        C^(-r) ≤ C^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by unfold r; linarith)
        _ = C^3 := by norm_cast
    unfold right
    rw [Real.div_rpow hc.le cp.le, div_eq_mul_inv, ← Real.rpow_neg cp.le,
      ← mul_assoc, mul_comm _ (C^_)]
    exact mul_le_mul_of_nonneg_right hp (by positivity)

end
end OnlineReachabilityPreservers.OffBaseRemark
