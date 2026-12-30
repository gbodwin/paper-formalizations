import Limit53
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Hierarchy.Upper Fintype Finset Filter
variable {m k a b n x y C i j q : ℕ}

variable {α c : ℝ}
theorem coefficient (hg : 0<γ) (hk : 0<k)
    (hc : c < 2/((γ:ℝ)*k)^power (k+1)) :
    ∀ᶠ l : ℕ in atTop, c*(dist l γ k:ℝ)^power (k+1)<2*((2*l-1:ℕ):ℝ)^k := by
  rw [Real.mul_rpow (by positivity) (by positivity)] at hc
  have e : c*(γ:ℝ)^power (k+1) < 2/(k:ℝ)^power (k+1) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hc
    rwa [mul_assoc]
  obtain ⟨N,h⟩ := eventually_atTop.mp (High.threshold 1 hk e)
  filter_upwards [eventually_ge_atTop (N+1)] with l v
  have w := h (2*l-1) (by omega)
  have j : dist l γ k=γ*High.len 1 (2*l-1) k := by
    unfold dist High.len
    rw [Nat.sub_add_cancel (by omega)];ring
  rw [j,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),← mul_assoc]
  exact w

theorem main53 (hg : 0<γ) (gc : Conjecture γ) (hk : 0<k)
    (hα : α < 1+1/(den γ k:ℝ)) (hc : c < 2/((γ:ℝ)*k)^power (k+1)) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ d : ℕ, D ≤ d → f d ≤ d + c*(d:ℝ)^power (k+1)) →
      ∀ s, High.Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  obtain ⟨η,hη,u⟩ := original53 hg gc hα
  obtain ⟨l,b,t,r⟩ := ((coefficient hg hk hc).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop D))).exists
  filter_upwards [u,(power_growth hη).eventually
    (eventually_ge_atTop (4*(l:ℝ)+4+γ))] with n v a
  have j : D≤dist l γ k := (le_trans (by omega : D≤2*l-1)
    (Nat.le_self_pow hk.ne' _)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  intro f g
  apply v l t a f
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (g _ j).trans_lt (by linarith)

theorem scales53 (hg : 0<γ) (gc : Conjecture γ) (hk : 0<k)
    (hα : α < 1+1/(den γ k:ℝ)) (hc : c < 2/((γ:ℝ)*k)^power (k+1))
    {u : ℕ → ℕ} (hs : Source.Slow (fun n => u n)) (hu : Tendsto u atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      f (dist (u n) γ k) ≤ (dist (u n) γ k:ℝ) + c*(dist (u n) γ k:ℝ)^power (k+1) →
      ∀ s, High.Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  obtain ⟨η,hη,v⟩ := original53 hg gc hα
  have m : 0<η/2 := by positivity
  filter_upwards [v,hs _ m,hu.eventually (coefficient hg hk hc),hu.eventually (eventually_ge_atTop 2),
    (power_growth m).eventually (eventually_ge_atTop ((γ:ℝ)+8)),eventually_ge_atTop (1:ℕ)]
    with n j s b t r h
  intro f y
  apply j (u n) t _ f
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linarith
  change (γ:ℝ)+8≤(n:ℝ)^(η/2) at r
  rw [show η=η/2+η/2 by ring,Real.rpow_add (show 0<(n:ℝ) by exact_mod_cast h)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) γ]
end Tower
end
