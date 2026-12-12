import OnlineReachabilityPreservers.FullSevenRainbowRoute

/-! Exact counts for the independent choices used in the two deletion rules. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OpenTurn
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K]

private def toggle (i : K) : Equiv.Perm (K → Bool) :=
  let flip := fun (σ : K → Bool) j => if j = i then !(σ j) else σ j
  have h : Function.Involutive flip := by
    intro σ
    funext j
    by_cases eq : j = i <;> simp [flip,eq]
  ⟨flip,flip,h,h⟩

private theorem split_bit (i : K) (a : Bool) (w : (K → Bool) → ℕ)
    (inv : ∀ σ, w (toggle i σ) = w σ) :
    2*(∑ σ, if σ i = a then w σ else 0) = ∑ σ, w σ := by
  let f (σ : K → Bool) := if σ i = a then w σ else 0
  change 2*(∑ σ, f σ) = _
  rw [two_mul,← Equiv.sum_comp (toggle i) f] -- reindex both sums, then restore one
  conv => lhs; rhs; rw [Equiv.sum_comp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have h : toggle i σ i = !(σ i) := by simp [toggle]
  unfold f
  rw [inv,h]
  cases a <;> cases eq : σ i <;> simp

theorem one_bit (i : K) (a : Bool) :
    2*(∑ σ : K → Bool, if σ i = a then 1 else 0 : ℕ) = Fintype.card (K → Bool) := by
  simpa using split_bit i a (fun _ => 1) (fun _ => rfl)

theorem three_bits {i j k : K} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a b c : Bool) :
    8*(∑ σ : K → Bool, if σ i = a ∧ σ j = b ∧ σ k = c then 1 else 0 : ℕ) =
      Fintype.card (K → Bool) := by
  have x := split_bit i a (fun σ => if σ j = b then (if σ k = c then 1 else 0) else 0)
    (by intro σ; simp [toggle,Ne.symm ij,Ne.symm ik])
  have y := split_bit j b (fun σ => if σ k = c then 1 else 0)
    (by intro σ; simp [toggle,Ne.symm jk])
  have z := one_bit k c
  simp only [ite_and]
  omega

end OnlineReachabilityPreservers.OpenTurn
