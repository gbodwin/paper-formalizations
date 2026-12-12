import OnlineReachabilityPreservers.SeparatorMinimum

/-! The weighted minimum still has strict loss after replication of
any smaller half-free family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C M B a b : ℕ}

theorem slot_increase (le : a ≤ b) :
    slots a + ((b : ℚ)-a) ≤ slots b := by
  unfold slots
  linarith [(change_bound le).2]

theorem slot_times (a b : ℕ) : a*slots b ≤ slots (a*b) := by
  unfold slots
  rw [Nat.cast_mul]
  linarith [times a b]

theorem Minimum.drop (h : Minimum n p k C M B) : StrictDrop n p k C M := by
  intro v q t hv hq small vn qp part ss free
  obtain ⟨out,nd,ok,bound⟩ := h.smaller_full hv hq small part ss free
  obtain ⟨union,sd,good,total⟩ := exists_disjoint_copies_with_budgets (half := false)
    (k := k) out nd ok vn qp
  have le : t*mass out ≤ B := total.ge.trans (h.full.2 union sd good)
  have le' : (t : ℚ)*mass out ≤ B := by exact_mod_cast le
  let W := (n-t*v)+(p-t*q)
  have cap : t*(v+q) ≤ n+p := by rw [Nat.mul_add]; omega
  have eq : ((n+p : ℕ) : ℚ) - ((t*(v+q) : ℕ) : ℚ) = W := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show n+p = W+t*(v+q) by unfold W; rw [Nat.mul_add]; omega)
  have balance := slot_increase cap
  rw [eq] at balance
  have pay : (t : ℚ)*(mass out + slots (v+q)) + W ≤ B + slots (n+p) := by
    rw [mul_add]
    linarith [slot_times t (v+q)]
  have strict : weight (t*mass part) + 2*(C : ℚ)*W < weight M := by
    refine lt_of_le_of_lt ?_ h.bad
    calc
      _ ≤ (t : ℚ)*(2*C*(mass out + slots (v+q))) + 2*C*W :=
        add_le_add_left ((times _ _).trans (mul_le_mul_of_nonneg_left bound (by positivity))) _
      _ = 2*(C : ℚ)*(t*(mass out + slots (v+q)) + W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left pay (by positivity)
  have lt : t*mass part < M := by
    by_contra! ge
    have low := mono ge
    have pos : 0 ≤ 2*(C : ℚ)*W := by positivity
    linarith
  have done : ((t*mass part : ℕ) : ℚ) + C*W < M := by
    linarith [(change_bound lt.le).2]
  exact_mod_cast done

theorem deficit_min (a b : ℕ) :
    weight (a+b) + gain (min a b) ≤ weight a + weight b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    exact deficit h
  rw [min_eq_right h,add_comm a b,add_comm (weight a)]
  exact deficit h

theorem slot_gain (a b : ℕ) :
    slots a + slots b + gain (min a b) ≤ slots (a+b) := by
  unfold slots
  rw [Nat.cast_add]
  linarith [deficit_min a b]

end OnlineReachabilityPreservers.Comparison.Separator
