import OnlineReachabilityPreservers.YewCapacity

/-! Fractional covers with arbitrary overlap. An integer denominator permits exact rational weights. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

def Covered (P : Corner rows → Prop) (B : ℕ) : Prop :=
  ∃ (g D : ℕ) (R : Fin g → Region rows) (k w : Fin g → ℕ),
    (∀ t, P t → D ≤ ∑ i, if (R i).has t then w i * (2*k i) else 0) ∧
    (∑ i, w i * ((holes (R i)).card + (R i).middle.card * (k i * (k i+1)))) < D*(B+1)

theorem Covered.pack {P : Corner rows → Prop} {B l : ℕ}
    (cover : Covered P B) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5)
    {f : Fin l → Corner rows} (valid : ∀ a, P (f a)) (h : Packed f) : l ≤ B := by
  obtain ⟨g,D,R,k,w,pay,cost⟩ := cover
  have bound : D*l < D*(B+1) := by
    have total := sum_le_sum (s := univ) fun a _ => pay _ (valid a)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm,sum_comm] at total
    refine lt_of_le_of_lt (total.trans (sum_le_sum ?_)) cost
    intro i _
    let s := univ.filter fun a => (R i).has (f a)
    have fit := h.bound one free (R i) s (fun _ ha => (mem_filter.mp ha).2) (k i)
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm,mul_assoc]
    exact Nat.mul_le_mul_left _ fit
  by_contra! low
  exact bound.not_ge (Nat.mul_le_mul_left D low)

theorem Covered.erase {P : Corner rows → Prop} {B : ℕ}
    (cover : Covered P B) (one : Unique rows) (free : HalfBridgeFree (Before rows) 5) :
    ∃ E : Finset (Fin p × Fin n), E.card ≤ 6*B ∧ ∀ t, P t → ¬ Disjoint (marks t) E := by
  by_contra fail
  obtain ⟨f,good,packed⟩ := Detour.greedy_rows (r := B) 6 marks P (fun t _ => six t)
    (fun E small => by
      by_contra miss
      exact fail ⟨E,small,fun t v dis => miss ⟨t,v,dis⟩⟩) (B+1) le_rfl
  exact Nat.not_succ_le_self _ (cover.pack one free good packed)

end OnlineReachabilityPreservers.Yew
