import OnlineReachabilityPreservers.QuillShield

/-! Many different answers remain after blocking other labels. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable [NeZero q] {e : Point n p} {D : Mask n p} {F : Finset (Mask n p)}

theorem cost_bound (h : ℕ) (wide : ∀ T ∈ F, h ≤ width T) (q : ℕ) [NeZero q] :
    cost q F (fun _ => 1) ≤ F.card / (q : ℚ)^h := by
  have pos := NeZero.pos q
  calc
    _ ≤ ∑ _T ∈ F, (1 : ℚ) / (q : ℚ)^h := sum_le_sum fun T m =>
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀
        (by exact_mod_cast pos : (1:ℚ) ≤ q) (wide T m))
    _ = _ := by simp [div_eq_mul_inv]

theorem trade (flex : Flexible rows k q S e) (away : Away e D)
    {h : ℕ} (offF : ∀ T ∈ F, Away e T) (wideF : ∀ T ∈ F, h ≤ width T)
    (hit : ∀ R, Joint rows k S e R → Clear D R → ∃ T ∈ F, T ≤ R) :
    1 < 2*((width D : ℚ)/q + (F.card : ℚ)/(q : ℚ)^h) := by
  let u : Mask n p → ℚ := fun _ => 1
  have away' (T) (m : T ∈ singles D ∪ F) : Away e T :=
    (mem_union.mp m).elim (other away) (offF T)
  have pay (R) (joint : Joint rows k S e R) : 1 ≤ bill (singles D ∪ F) u R := by
    have someT : ∃ T ∈ singles D ∪ F, T ≤ R := by
      by_cases clear : Clear D R
      · obtain ⟨T,m,le⟩ := hit R joint clear
        exact ⟨T,mem_union_right _ m,le⟩
      rw [clear_iff] at clear
      push Not at clear
      obtain ⟨T,m,le⟩ := clear
      exact ⟨T,mem_union_left _ m,le⟩
    obtain ⟨T,m,le⟩ := someT
    exact le_trans (by simp [le,u]) (single_le_sum
      (f := fun T => if T ≤ R then u T else 0)
      (fun _ _ => by unfold u; split <;> norm_num) m)
  have big := cover flex away' (w := u) (fun _ _ => zero_le_one) pay
  have bound : cost q (singles D ∪ F) u ≤ cost q (singles D) u + cost q F u := by
    unfold cost u
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have low : cost q (singles D) u ≤ (width D : ℚ)/q := by
    have small := cost_bound (F := singles D) 1 (fun _ m => (alone m).ge) q
    rw [pow_one] at small
    exact small.trans (div_le_div_of_nonneg_right (by exact_mod_cast limit D) (by positivity))
  exact big.trans_le (mul_le_mul_of_nonneg_left
    (bound.trans (add_le_add low (cost_bound h wideF q))) (by norm_num))

open Classical in
noncomputable def fresh (rows : Family n p) (k : ℕ) (S : Finset (Point n p))
    (e : Point n p) (a : Role) (D : Mask n p) :=
  (keys rows k S e a).filter fun T => Clear D T

theorem remain (flex : Flexible rows k q S e) (away : Away e D)
    {l : ℕ} (safe : BridgeFree (Before rows) l) (a : Role) :
    1 < 2*((width D : ℚ)/q + ((fresh rows k S e a D).card : ℚ)/(q : ℚ)^(2*l)) := by
  classical
  refine trade flex away (fun _ m => off (mem_filter.mp m).1)
    (fun _ m => wide safe (mem_filter.mp m).1) ?_
  intro R joint clear
  obtain ⟨T,m,le⟩ := seen joint a
  exact ⟨T,mem_filter.mpr ⟨m,clear.1.mono_left le.1,clear.2.mono_left le.2⟩,le⟩

end OnlineReachabilityPreservers.Comparison.Quill
