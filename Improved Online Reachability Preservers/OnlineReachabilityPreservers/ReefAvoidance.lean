import OnlineReachabilityPreservers.ReefRestriction

/-! All the forbidden labels may depend on the chosen incidence.
The new bridge is contained in the same set on which we started. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Reef
open Finset Corner Quill
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B d : ℕ} {rows : Family n p} {S T : Finset (Point n p)}
  {e : Point n p} {f : Palette n p q} {b : Bridge (Before rows) d}

variable {D : Mask n p} [NeZero q]

theorem escape (st : Stable rows k q S) (on : e ∈ S)
    (away : Away e D) (few : 2*width D ≤ q) :
    ∃ d, d+2 ≤ k ∧ ∃ b : Bridge (Before rows) d,
      InSet S b ∧ Uses e b ∧ Clear D (labels b,vertices b) := by
  have small : Cheap e q (singles D) (fun _ => 1) := by
    refine ⟨fun _ h => other away h,fun _ _ => zero_le_one,?_⟩
    have bound := cost_bound (F:=singles D) 1 (fun _ h => (alone h).ge) q
    rw [pow_one] at bound
    apply le_trans (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℚ) ≤ 2))
    have pos : (0:ℚ) < q := by exact_mod_cast NeZero.pos q
    rw [← mul_div_assoc,div_le_iff₀ pos,one_mul]
    exact_mod_cast (Nat.mul_le_mul_left 2 (limit D)).trans few
  obtain ⟨f,m,low⟩ := choice small (st e on)
  obtain ⟨_,d,lim,b,ok,use,left,right⟩ := mem_filter.mp m
  have safe : Clear D (boxOf e f) := by
    rw [clear_iff]
    intro T h le
    apply low.not_ge
    exact le_trans (by simp [le]) (single_le_sum
      (f := fun t => if t ≤ boxOf e f then (1:ℚ) else 0)
      (fun _ _ => by split <;> norm_num) h)
  exact ⟨d,lim,b,ok,use,safe.1.mono_left left,safe.2.mono_left right⟩

end OnlineReachabilityPreservers.Comparison.Reef
