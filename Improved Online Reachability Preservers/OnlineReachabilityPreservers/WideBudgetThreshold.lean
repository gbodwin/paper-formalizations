import OnlineReachabilityPreservers.WideBudgetMaximum

/-! One inequality in the budgets suffices at each fixed cutoff.
The more detailed Region test can allow smaller numerical constants. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
variable {n p k : ℕ} {mode : Bool}

def numerator (mode : Bool) : ℕ := if mode then 25 else 4
def denominator (mode : Bool) : ℕ := if mode then 18 else 3
def cutoff (mode : Bool) : ℕ := if mode then 6 else 7

def coefficient (mode : Bool) (k : ℕ) :=
  if mode then
    let h := k-4
    max ((11*(h+6))^18) ((10000*(h-1))^15)
  else
    let h := k-5
    let B := lengthFactor h
    max (max (B^3) ((B^20*cycleFactor h^3)^3)) (15000000000^4)

private theorem linear {a b C : ℕ} (nz : b ≠ 0) (ab : b ≤ a)
    (room : C^b*n^a ≤ p^b) : C*n ≤ p := by
  by_cases zero : n=0
  · simp [zero]
  apply (Nat.pow_le_pow_iff_left nz).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<n) ab)).trans room

private theorem both {x y u v : ℕ} (le : max x y * u ≤ v) :
    x*u ≤ v ∧ y*u ≤ v :=
  ⟨(Nat.mul_le_mul_right _ (le_max_left ..)).trans le,
   (Nat.mul_le_mul_right _ (le_max_right ..)).trans le⟩

private theorem full_region {h : ℕ}
    (room : max (max (lengthFactor h^3) ((lengthFactor h^20*cycleFactor h^3)^3))
      (15000000000^4)*n^4 ≤ p^3) : FullRange n p h := by
  have b := both room
  have a := both b.1
  exact ⟨linear (by decide : 3 ≠ 0) (by decide : 3 ≤ 4) a.1,b.2,
    .inr (.inr (linear (by decide : 3 ≠ 0) (by decide : 3 ≤ 4) a.2))⟩

private theorem half_region {h : ℕ}
    (room : max ((11*(h+6))^18) ((10000*(h-1))^15)*n^25 ≤ p^18) : HalfRange n p h := by
  have a := both room
  refine ⟨?_,a.2⟩
  rw [mul_right_comm]
  exact linear (by decide : 18 ≠ 0) (by decide : 18 ≤ 25) a.1

theorem region (large : cutoff mode ≤ k)
    (room : coefficient mode k * n^numerator mode ≤ p^denominator mode) :
    Region mode n p k := by
  cases mode <;> simp only [cutoff,coefficient,numerator,denominator,Region,Bool.false_eq_true,↓reduceIte] at large room ⊢
  · exact ⟨large,full_region (h:=k-5) room⟩
  exact ⟨large,half_region (h:=k-4) room⟩

end OnlineReachabilityPreservers.WideBudget
