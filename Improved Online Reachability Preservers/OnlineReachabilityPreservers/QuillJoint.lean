import OnlineReachabilityPreservers.QuillLayers

/-! A fractional cover bound for simultaneous answers across all four roles. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable {e : Point n p} {F : Finset (Mask n p)} {w : Mask n p → ℚ}
variable [NeZero q]

def Flexible (rows : Family n p) (k q : ℕ) (S : Finset (Point n p))
    (e : Point n p) : Prop :=
  ∀ (F : Finset (Mask n p)) (w : Mask n p → ℚ), Cheap e q F w →
    ∃ R : Mask n p, Joint rows k S e R ∧ bill F w R < 1

theorem flexible (on : e ∈ level rows k q (j+1)) :
    Flexible rows k q (level rows k q j) e := by
  classical
  rw [level,keep] at on
  intro F w h
  obtain ⟨f,m,small⟩ := choice h (mem_filter.mp on).2
  exact ⟨_,(mem_filter.mp m).2,small⟩

omit [NeZero q] in
theorem cover (flex : Flexible rows k q S e) (off : ∀ T ∈ F, Away e T)
    (pos : ∀ T ∈ F, 0 ≤ w T)
    (hit : ∀ R, Joint rows k S e R → 1 ≤ bill F w R) :
    1 < 2 * cost q F w := by
  by_contra! low
  obtain ⟨R,joint,small⟩ := flex F w ⟨off,pos,low⟩
  exact small.not_ge (hit R joint)

theorem many (flex : Flexible rows k q S e) {h : ℕ} (off : ∀ T ∈ F, Away e T)
    (wide : ∀ T ∈ F, h ≤ width T)
    (hit : ∀ R, Joint rows k S e R → ∃ T ∈ F, T ≤ R) :
    q^h < 2*F.card := by
  have pq := NeZero.pos q
  let u : Mask n p → ℚ := fun _ => 1
  have way (R) (a : Joint rows k S e R) : 1 ≤ bill F u R := by
    obtain ⟨T,m,sub⟩ := hit R a
    exact le_trans (by simp [sub,u])
      (single_le_sum (f := fun T => if T ≤ R then u T else 0)
        (fun T _ => by unfold u; split <;> norm_num) m)
  have big := cover flex off (w := u) (fun _ _ => zero_le_one) way
  have small : cost q F u ≤ F.card / (q : ℚ)^h := by
    calc
      _ ≤ ∑ _T ∈ F, (1 : ℚ) / (q : ℚ)^h := sum_le_sum fun T m =>
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀
          (by exact_mod_cast pq : (1:ℚ) ≤ q) (wide T m))
      _ = _ := by simp [div_eq_mul_inv]
  have lt : 1 < 2*((F.card : ℚ)/(q : ℚ)^h) := by linarith
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at lt
  exact_mod_cast lt

end OnlineReachabilityPreservers.Comparison.Quill
