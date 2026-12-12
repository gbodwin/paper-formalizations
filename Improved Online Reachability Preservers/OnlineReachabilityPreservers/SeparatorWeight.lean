import OnlineReachabilityPreservers.ComparisonBoundary

/-! An increasing subadditive weight with a definite deficit on addition.
The deficit depends only on the smaller summand. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
variable {a b i : ℕ}

def rate (i : ℕ) : ℚ := 1 + 1 / ((Nat.log 2 (i+1) : ℚ) + 1)
def weight (n : ℕ) : ℚ := ∑ i ∈ range n, rate i
def slots (n : ℕ) : ℚ := 3*n - weight n
def divisor (n : ℕ) : ℕ := (Nat.log 2 n+1)*(Nat.log 2 n+2)
def gain (n : ℕ) : ℚ := (n : ℚ) / divisor n

theorem rate_range (i : ℕ) : 1 ≤ rate i ∧ rate i ≤ 2 := by
  unfold rate
  have h : (1 : ℚ) / ((Nat.log 2 (i+1) : ℚ) + 1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by simp)
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  linarith

theorem change_bound (ab : a ≤ b) :
    (b : ℚ) - a ≤ weight b - weight a ∧ weight b - weight a ≤ 2*((b : ℚ)-a) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ab
  simp only [weight,sum_range_add,add_sub_cancel_left,Nat.cast_add]
  constructor
  · simpa using sum_le_sum (s := range t) (fun i _ => (rate_range (a+i)).1)
  simpa [mul_comm] using sum_le_sum (s := range t) (fun i _ => (rate_range (a+i)).2)

theorem mono : Monotone weight := by
  intro a b h
  have ab : (a : ℚ) ≤ b := by exact_mod_cast h
  linarith [(change_bound h).1]

theorem bounds (n : ℕ) :
    (n : ℚ) ≤ weight n ∧ weight n ≤ 2*n ∧ (n : ℚ) ≤ slots n ∧ slots n ≤ 2*n := by
  obtain ⟨l,h⟩ := change_bound (Nat.zero_le n)
  have e : weight 0 = 0 := by simp [weight]
  unfold slots
  norm_num at l h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem gap (ia : i < a) (ab : a ≤ b) :
    rate (b+i) + 1 / (divisor a : ℚ) ≤ rate i := by
  have step : Nat.log 2 (i+1)+1 ≤ Nat.log 2 (b+i+1) := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) (by omega : i+1 ≠ 0)]
    exact Nat.log_mono_right (by omega)
  have hi := Nat.log_mono_right (b := 2) ia
  have lo : (Nat.log 2 (i+1) : ℚ)+1 ≤ Nat.log 2 (b+i+1) := by exact_mod_cast step
  have hi' : (Nat.log 2 (i+1) : ℚ) ≤ Nat.log 2 a := by exact_mod_cast hi
  let t : ℚ := Nat.log 2 (i+1)
  have pos : 0 ≤ t := by unfold t; positivity
  have h : 1 / (divisor a : ℚ) ≤ 1 / ((t+1)*(t+2)) := by
    apply one_div_le_one_div_of_le (by positivity)
    unfold divisor
    push_cast
    exact mul_le_mul (by unfold t; linarith) (by unfold t; linarith) (by positivity) (by positivity)
  have j : 1 / ((Nat.log 2 (b+i+1) : ℚ)+1) ≤ 1/(t+2) :=
    one_div_le_one_div_of_le (by positivity) (by unfold t; linarith)
  have id : 1/(t+2) + 1/((t+1)*(t+2)) = 1/(t+1) := by
    field_simp
    ring
  change 1 + _ + _ ≤ 1 + 1/(t+1)
  linarith

theorem deficit (ab : a ≤ b) :
    weight (a+b) + gain a ≤ weight a + weight b := by
  have h := sum_le_sum (s := range a) (fun i hi => gap (mem_range.mp hi) ab)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one_div] at h
  unfold gain weight
  rw [add_comm a b,sum_range_add]
  linarith

theorem subadd (a b : ℕ) : weight (a+b) ≤ weight a + weight b := by
  wlog h : a ≤ b generalizing a b
  · simpa [add_comm] using this b a (le_of_not_ge h)
  exact (le_add_of_nonneg_right (by unfold gain; positivity : 0 ≤ gain a)).trans (deficit h)

theorem times (a b : ℕ) : weight (a*b) ≤ a*weight b := by
  induction a with
  | zero => simp [weight]
  | succ a ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (subadd _ _).trans (add_le_add_left ih _)

end OnlineReachabilityPreservers.Comparison.Separator
