import WeightedAdditive.FiniteLaw
open Finset
open scoped Classical
noncomputable section
namespace WA
variable {V : Type} {G : Graph V} {F H A B : Ed V} {Z Y : Finset V}
  {x y z : V} {a b c : ℝ} {i j d : ℕ}

variable [Fintype V] (r : Rate)
local notation "n" => Fintype.card V

def Hit (T S : Finset V) := ¬Disjoint S T

theorem hit_prob (T : Finset V) : (bern V r).prob (Hit T) = 1-(1-r.p)^#T := by
  have h := (bern V r).complement (fun S => Disjoint S T)
  rw [avoid] at h
  exact eq_sub_of_add_eq h

theorem both_prob (U T : Finset V) :
    (bern V r).prob (fun S => Hit U S ∧ Hit T S) =
      1 - (1-r.p)^#U - (1-r.p)^#T + (1-r.p)^#(U ∪ T) := by
  have eq : ∀ S, ind (Hit U S ∧ Hit T S) + ind (Disjoint S U) + ind (Disjoint S T)
      = 1 + ind (Disjoint S (U ∪ T)) := by
    intro S
    by_cases h : Disjoint S U <;> by_cases g : Disjoint S T <;>
      simp [Hit,ind,disjoint_union_right,h,g]
  have e := congrArg (bern V r).avg (funext eq)
  simp only [Law.add,Law.const] at e
  have u := avoid r U
  have t := avoid r T
  have v := avoid r (U ∪ T)
  unfold Law.prob at *
  linarith

theorem single_prob (x : V) : (bern V r).prob (fun S => x ∈ S) = r.p := by
  have eq : Hit {x} = fun S => x ∈ S := by funext S; simp [Hit]
  simpa [eq] using hit_prob r {x}

theorem two_prob (x y : V) (h : x ≠ y) :
    (bern V r).prob (fun S => x ∈ S ∧ y ∈ S) = r.p^2 := by
  have a := both_prob r {x} {y}
  simp only [Hit,disjoint_singleton_right,not_not,card_singleton,
    singleton_union,card_pair h] at a
  rw [a]
  ring

theorem first_moment :
    (bern V r).avg (fun S => (#S : ℝ)) = n * r.p := by
  have eq : ∀ S : Finset V, (#S : ℝ) = ∑ x : V, ind (x ∈ S) :=
    fun S => by simpa using ind_card univ (fun x => x ∈ S)
  have h := (bern V r).summation univ (fun x S => ind (x ∈ S))
  rw [funext eq,h]
  change (∑ x : V, (bern V r).prob (fun S => x ∈ S)) = _
  simp [single_prob]

theorem second_moment :
    (bern V r).avg (fun S => (#S : ℝ)^2) ≤ n*r.p + (n*r.p)^2 := by
  have eq : ∀ S : Finset V, (#S : ℝ)^2 = ∑ x : V, ∑ y : V, ind (x ∈ S ∧ y ∈ S) := by
    intro S
    have e : (#S : ℝ) = ∑ x : V, ind (x ∈ S) := by
      simpa using ind_card univ (fun x => x ∈ S)
    rw [sq,e,sum_mul]
    simp only [ind_and,mul_sum]
  have pair : ∀ x y : V, (bern V r).prob (fun S => x ∈ S ∧ y ∈ S) ≤
      (if x = y then r.p else 0) + r.p^2 := by
    intro x y
    by_cases h : x = y
    · subst y; simp [single_prob,sq_nonneg]
    simp [two_prob r x y h,h]
  rw [funext eq,(bern V r).summation univ (fun x S => ∑ y : V, ind (x ∈ S ∧ y ∈ S))]
  calc
    _ ≤ ∑ _ : V, (r.p + n*r.p^2) := by
      apply sum_le_sum
      intro x _
      rw [(bern V r).summation univ (fun y S => ind (x ∈ S ∧ y ∈ S))]
      apply (sum_le_sum (fun y _ => pair x y)).trans
      simp [sum_add_distrib]
    _ = _ := by simp; ring

omit [Fintype V] in
theorem power_tail (m : ℕ) : (1-r.p)^m * (1+m*r.p) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr r.hi) _)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg r.p),sq_nonneg r.p]

theorem good_hit {T : Finset V} (h : 1 ≤ 6*#T*r.p) :
    1/7 ≤ (bern V r).prob (Hit T) := by
  rw [hit_prob]
  have m := mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr r.hi) (#T))
  linarith [power_tail r (#T)]

theorem good_both {U T : Finset V} (h : 1 ≤ 6*#U*r.p) (g : 1 ≤ 6*#T*r.p) :
    1/49 ≤ (bern V r).prob (fun S => Hit U S ∧ Hit T S) := by
  have u := good_hit r h
  have t := good_hit r g
  rw [hit_prob] at u t
  have b := pow_le_pow_of_le_one (sub_nonneg.mpr r.hi) (by linarith [r.lo] : 1-r.p ≤ 1)
    (card_union_le U T)
  rw [pow_add] at b
  rw [both_prob]
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr t)]

def rate (k m : ℕ) : Rate where
  p := min ((k:ℝ)/m) 1
  lo := le_min (by positivity) zero_le_one
  hi := min_le_right _ _

theorem mean_le (k : ℕ) (hn : 0 < n) :
    (bern V (rate k n)).avg (fun S => (#S : ℝ)) ≤ k := by
  rw [first_moment]
  have a : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) a.le).trans
    (le_of_eq (mul_div_cancel₀ _ a.ne'))

omit [Fintype V] in
theorem sufficient {k m w : ℕ} (hm : 0 < m) (h : m ≤ 6*k*w) :
    1 ≤ 6*(w:ℝ)*(rate k m).p := by
  have a : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hw : 1 ≤ w := by
    by_contra hh
    have : w = 0 := by omega
    simp [this] at h
    omega
  have b : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  unfold rate
  simp only
  rcases min_choice ((k:ℝ)/m) 1 with eq|eq
  · rw [eq,← mul_div_assoc,le_div_iff₀ a,one_mul]
    have t : (m:ℝ) ≤ 6*k*w := by exact_mod_cast h
    linarith
  rw [eq]; linarith

end WA
