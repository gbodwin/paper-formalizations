import OnlineReachabilityPreservers.SluiceSlots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Each cut charges a selected incidence to one of two sets of slots
or to a crossing incidence. This proves the converse, also for parallel edges. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Sluice
open Finset
variable {V I E : Type*} [DecidableEq V] [DecidableEq I] {B : Finset E} {b a H : ℕ}

theorem covered {v : E → V} (fit : Within v B b) (T : Finset V) :
    (B.filter fun e => v e ∈ T).card ≤ T.card*b := by
  rw [card_eq_sum_card_fiberwise (s := B.filter fun e => v e ∈ T) (f := v) (t := T) (fun _ m => (mem_filter.mp m).2)]
  have step (x : V) (_ : x ∈ T) : ((B.filter fun e => v e ∈ T).filter fun e => v e = x).card ≤ b :=
    (card_le_card (filter_subset_filter _ (filter_subset _ B))).trans (fit x)
  exact (sum_le_sum step).trans_eq (by simp)

variable [Fintype V] [Fintype E] {v : E → V} {i : E → I}

theorem necessary (size : H ≤ B.card) (left : Within v B b) (right : Within i B a) :
    Cuts v i b a H := by
  classical
  intro T R
  have sub : B ⊆ ((B.filter fun e => v e ∈ Tᶜ) ∪ (B.filter fun e => i e ∈ R)) ∪
      across v i T R := by
    intro e m
    by_cases h : v e ∈ T
    · by_cases r : i e ∈ R
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,r⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,r⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,mem_compl.mpr h⟩))
  have total := (size.trans (card_le_card sub)).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (covered left Tᶜ) (covered right R))) le_rfl))
  have eq : (Tᶜ).card*b + T.card*b = Fintype.card V*b := by
    rw [← Nat.add_mul,card_compl_add_card]
  omega

theorem exactTest [Fintype I] :
    Cuts v i b a H ↔ ∃ S : Finset E, H ≤ S.card ∧ Within v S b ∧ Within i S a :=
  ⟨select v i,fun ⟨_,size,left,right⟩ => necessary size left right⟩

end OnlineReachabilityPreservers.Sluice
