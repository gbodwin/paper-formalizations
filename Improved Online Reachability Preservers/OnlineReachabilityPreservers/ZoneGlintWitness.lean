import OnlineReachabilityPreservers.ZoneGlintTransfer

/-! Full witnesses for the mixed powers and every strict larger-budget exponent. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.FourFrontier
open Comparison Real
local notation "Before" => SourceAudit.BeforeIn
noncomputable section
variable {x y z a b : ℝ} {n p B : ℕ}
variable {α : ℝ}

theorem product (root : Root α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 1/4 ≤ 3*a+2*b) (big : boundary α < 3*a+4*b) :
    ∃ C ≥ (1:ℝ), ∀ {n p : ℕ}, 0 < n → 0 < p →
      (∃ rows : Family n p, LiteralHalf 4 rows) →
      ∃ H T, HalfMaximum n p 4 H ∧ Witness n p 4 T ∧ T ≤ H ∧
        (H:ℝ) ≤ C*((n:ℝ)^a*(p:ℝ)^b)*(T:ℝ) := by
  obtain ⟨i,A,cert⟩ := (iterations root ha hb).mpr ⟨small,big⟩
  obtain ⟨C,c,H⟩ := transfer (i:=i) (fun x y => a*x+b*y) A
    (fun x y hx hy => by positivity) cert
  refine ⟨C,c,?_⟩
  intro n p hn hp feas
  rw [rpow_def_of_pos (by exact_mod_cast hn : 0 < (n:ℝ)),
    rpow_def_of_pos (by exact_mod_cast hp : 0 < (p:ℝ)),← exp_add,
    mul_comm (log (n:ℝ)),mul_comm (log (p:ℝ))]
  exact H hn hp feas

def Guarantee (b : ℝ) : Prop :=
  ∃ C ≥ (1:ℝ), ∀ {n p : ℕ}, 0 < n → 0 < p →
    (∃ rows : Family n p, LiteralHalf 4 rows) →
    ∃ H T, HalfMaximum n p 4 H ∧ Witness n p 4 T ∧ T ≤ H ∧
      (H:ℝ) ≤ C*(max (n:ℝ) (p:ℝ))^b*(T:ℝ)

theorem limit (root : Root α) (h : boundary α/4 < b) : Guarantee b := by
  obtain ⟨i,A,cert⟩ := (larger root).mpr h
  have hb : 0 ≤ b := by unfold boundary at h; linarith [root.1.2]
  obtain ⟨C,c,H⟩ := transfer (i:=i) (fun x y => b*max x y) A
    (fun x y hx _ => mul_nonneg hb (hx.trans (le_max_left ..))) cert
  refine ⟨C,c,?_⟩
  intro n p hn hp feas
  have a0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have b0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have eq : log (max (n:ℝ) p) = max (log n) (log p) := by
    rcases le_total (n:ℝ) p with d|d
    · rw [max_eq_right d,max_eq_right (log_le_log a0 d)]
    rw [max_eq_left d,max_eq_left (log_le_log b0 d)]
  rw [rpow_def_of_pos (a0.trans_le (le_max_left ..)),eq,mul_comm _ b]
  exact H hn hp feas

theorem concrete : Guarantee (9957/100000) := by
  have lo : 0 < onlineCubic (35043/50000) := by norm_num [onlineCubic]
  have hi : onlineCubic (701/1000) < 0 := by norm_num [onlineCubic]
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc' (by norm_num : (35043:ℝ)/50000 ≤ 701/1000)
    (show Continuous onlineCubic by unfold onlineCubic; fun_prop).continuousOn
    (show 0 ∈ Set.Icc (onlineCubic (701/1000)) (onlineCubic (35043/50000)) from ⟨hi.le,lo.le⟩)
  have ht : 35043/50000 < a := ha.1.lt_of_ne fun e => lo.ne' (e ▸ hz)
  have hu : a < 701/1000 := ha.2.lt_of_ne fun e => hi.ne (e ▸ hz)
  exact limit (α:=a) ⟨⟨by linarith,hu⟩,hz⟩ (by unfold boundary;linarith)

end
end OnlineReachabilityPreservers.FourFrontier
