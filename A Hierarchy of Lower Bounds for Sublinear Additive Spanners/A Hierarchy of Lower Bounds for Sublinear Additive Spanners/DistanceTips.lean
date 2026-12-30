import BudgetTips
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Filter
variable {k : ℕ} {c : ℝ}

theorem layerLe (hg : 0<γ) (hk : 0<k) (hl : 1≤l) : l ≤ dist l γ k := by
  exact ((show l≤2*l-1 by omega).trans (Nat.le_self_pow hk.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem selectDistance (hg : 0<γ) (hk : 0<k) (pc : 0≤c)
    (hc : c < 2/((γ:ℝ)*k)^power (k+1)) :
    ∀ᶠ d : ℕ in atTop, ∃ l t : ℕ, 2≤l ∧ l≤d ∧ t≤d ∧ d=t+dist l γ k ∧
      c*(d:ℝ)^power (k+1)<2*((2*l-1:ℕ):ℝ)^k := by
  obtain ⟨N,H⟩ := eventually_atTop.mp (spacing hg hk hc)
  filter_upwards [eventually_ge_atTop (dist (N+2) γ k)] with d u
  have m : ∃ i : ℕ, d<dist (N+2+i+1) γ k := ⟨d,
    lt_of_lt_of_le (by omega) (layerLe hg hk (by omega))⟩
  let l := N+2+Nat.find m
  have a : d<dist (l+1) γ k := Nat.find_spec m
  have b : dist l γ k≤d := by
    unfold l
    cases e : Nat.find m with
    | zero => exact u
    | succ i =>
      have v := Nat.find_min m (show i<Nat.find m by omega)
      exact le_of_not_gt v
  have g : 2≤l := by unfold l;omega
  refine ⟨l,d-dist l γ k,g,(layerLe hg hk (by omega)).trans b,by omega,
    (Nat.sub_add_cancel b).symm,?_⟩
  have j : 0≤power (k+1) := by
    unfold power;apply sub_nonneg.mpr
    exact div_le_self (by norm_num) (by push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) k)])
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (by exact_mod_cast a.le : (d:ℝ) ≤ dist (l+1) γ k) j) pc)
    (H l (by unfold l;omega))

theorem roomTips {η : ℝ} {u : ℕ → ℕ} (hu : Source.Slow (fun n => u n))
    (h : 0<η) (γ : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4*(u n:ℝ)+4+γ ≤ (n:ℝ)^η := by
  have g : 0<η/2 := by positivity
  filter_upwards [hu _ g,(power_growth g).eventually (eventually_ge_atTop (8+(γ:ℝ))),
    eventually_ge_atTop (1:ℕ)] with n s j b
  have p : 0<(n:ℝ) := by exact_mod_cast b
  rw [show η=η/2+η/2 by ring,Real.rpow_add p]
  nlinarith [show 0≤(γ:ℝ) by positivity]

end Tower
end
