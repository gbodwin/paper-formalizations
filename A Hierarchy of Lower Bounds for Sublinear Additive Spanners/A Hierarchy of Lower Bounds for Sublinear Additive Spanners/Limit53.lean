import Orders53
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Hierarchy.Upper Fintype Finset Filter
variable {m k a b n x y C i j q : ℕ}

theorem dimension {α : ℝ} (hg : 0 < γ) (hα : α < 1+1/(den γ k:ℝ)) :
    ∃ h : ℕ, 0 < h ∧ α*envelope γ h k < High.demand γ h k := by
  have hp : 0 < (den γ k:ℝ) := by exact_mod_cast denPositive hg k
  have s := (lt_div_iff₀ hp).mp (show α-1 < 1/(den γ k:ℝ) by linarith)
  have t : 0 < (den γ k:ℝ)+1-α*den γ k := by linarith
  obtain ⟨h,m⟩ := exists_nat_gt (max 0 (α*High.cost γ 10 k / ((den γ k:ℝ)+1-α*den γ k)))
  rw [max_lt_iff] at m
  have q := (div_lt_iff₀ t).mp m.2
  have e : (γ+1)*2^k = den γ k+1 := by
    have := denPositive hg k
    unfold den at *
    omega
  refine ⟨h,by exact_mod_cast m.1,?_⟩
  rw [High.demand,e,envelope,High.split_cost hg]
  rw [High.split_cost hg] at q
  push_cast at q ⊢
  linarith

theorem original53 (hg : 0 < γ) (gc : Conjecture γ)
    {α : ℝ} (hα : α < 1+1/(den γ k:ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 2≤l → 4*(l:ℝ)+4+γ ≤ (n:ℝ)^η →
      ∀ f : ℕ → ℝ, f (dist l γ k) < ((dist l γ k+2*(2*l-1)^k:ℕ):ℝ) →
      ∀ s, High.Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  obtain ⟨h,hh,hb⟩ := dimension hg hα
  obtain ⟨N,hN⟩ := eventually_atTop.mp (family53 hg gc h k)
  have ha : 0 < budgetExp γ h k := by unfold budgetExp;omega
  obtain ⟨η,hη,E⟩ := round_scale (show 0<envelope γ h k from High.cost_pos _ _ _)
    (show 0 < High.demand γ h k by unfold High.demand; positivity) ha hb
  refine ⟨η,hη,?_⟩
  filter_upwards [E,(power_growth hη).eventually (eventually_ge_atTop ((N:ℝ)+1))] with n e a
  obtain ⟨m,cap,large,u⟩ := e
  have hm := (Nat.le_self_pow ha.ne' (N+1)).trans (u (N+1) (by push_cast;exact a))
  intro l hl hsmall f hf s O
  obtain ⟨_,_,_,q,z,_,c,b⟩ := hN m (by omega) l hl (u (4*l+4+γ) (by push_cast; exact hsmall))
  exact large.trans (by exact_mod_cast b.trans (output z (c.trans cap) O hf))
end Tower
end
