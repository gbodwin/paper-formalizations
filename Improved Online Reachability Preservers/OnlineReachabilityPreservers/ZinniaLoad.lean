import OnlineReachabilityPreservers.ZinniaSingle

/-! Weight the endpoint pairs and pay only for missing forward comparisons. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def gaps (rows : Fin p → List (Fin n)) : Finset (Ends n) :=
  univ.filter fun e => ¬ ∃ a, Before rows a e.1 e.2

abbrev Weight (n : ℕ) := Ends n → ℕ

noncomputable def load (rows : Fin p → List (Fin n)) (w : Weight n) (q : Place n p) :=
  ∑ e ∈ gaps rows, (if q ∈ visits rows e then w e else 0)

noncomputable def bill (rows : Fin p → List (Fin n)) (w : Weight n) :=
  ∑ e ∈ gaps rows, w e

theorem total (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (w : Weight n) : (∑ q, load rows w q) ≤ bill rows w := by
  unfold load bill
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_filter]
  have norm (S : Finset (Place n p)) : univ.filter (· ∈ S) = S := by ext; simp
  simp only [norm,sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (once e one free)).trans_eq (one_mul _)

noncomputable def heavy (rows : Fin p → List (Fin n)) (w : Weight n) (D : ℕ) :=
  univ.filter fun q => D ≤ load rows w q

theorem heavy_cost (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (w : Weight n) (D : ℕ) :
    D * (heavy rows w D).card ≤ bill rows w := by
  have each := sum_le_sum (s := heavy rows w D)
    (f := fun _ => D) (g := load rows w) fun _ m => (mem_filter.mp m).2
  rw [sum_const,smul_eq_mul,mul_comm] at each
  exact each.trans ((sum_le_sum_of_subset (subset_univ _)).trans (total one free w))

end OnlineReachabilityPreservers.Zinnia
