import OnlineReachabilityPreservers.BudgetCells

/-! A positive fraction of the whole square of logarithmic budgets,
with one uniform loss and one witness per successful closed rectangle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetGrid
open Finset
variable {k : ℕ}

theorem offsets (r : ℕ) : (∑ i ∈ range (r+1), i) + (∑ i ∈ range r, (i+1)) = r*(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ _ (r+1),sum_range_succ (fun i => i+1) r]
    nlinarith

theorem total (half : Bool) (two : 2 ≤ k) (m r : ℕ) :
    (2*r+1)*(15*m-656) ≤ 47*r*(r+1)+95*(cells half k m).card := by
  have u := sum_le_sum (s:=range (r+1)) (fun i _ => diagonal half two m i true)
  have v := sum_le_sum (s:=range r) (fun i _ => diagonal half two m i false)
  simp only [Bool.false_eq_true,↓reduceIte,sum_const,card_range,smul_eq_mul,
    sum_add_distrib,← mul_sum] at u v
  rw [← mul_sum (range (r+1)) (fun i : ℕ => i) 47] at u
  have bound := pack (cells half k m) r
  have off := offsets r
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at off
  nlinarith only [u,v,bound,off]

theorem count (half : Bool) (two : 2 ≤ k) (m : ℕ) :
    (15*m-656)^2 ≤ 4465*(cells half k m).card := by
  let A := 15*m-656
  let r := A/47
  have upper : (2*r+1)*A ≤ 47*r*(r+1)+95*(cells half k m).card := total half two m r
  have z : 0 ≤ ((A:ℤ)-47*r)*(47*(r+1)-A) := mul_nonneg (by unfold r; omega) (by unfold r; omega)
  change A^2 ≤ _
  zify at upper ⊢
  nlinarith only [upper,z]

/-- At least one in twenty exponent pairs works. Each success supplies
one family for the entire closed box and both competitor classes. -/
theorem density (half : Bool) (two : 2 ≤ k) (m : ℕ) (large : 12000 ≤ m) :
    (m+1)^2 ≤ 20*(cells half k m).card := by
  have eq : 15*m-656+656 = 15*m := by omega
  have c := count half two m
  nlinarith only [c,congrArg (fun x : ℕ => x^2) eq,eq,large,Nat.mul_le_mul_left m large]

end OnlineReachabilityPreservers.BudgetGrid
