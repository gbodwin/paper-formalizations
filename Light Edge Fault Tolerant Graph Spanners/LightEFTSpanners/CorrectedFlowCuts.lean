import LightEFTSpanners.CorrectedFlowUpdate
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The cut certificate uses the actual integral capacities, with
one outgoing arc per ordered vertex pair. It applies to asymmetric
networks as well as to symmetric encodings of undirected edges. -/
namespace LightEFTSpanners.Flow
open Finset
variable {n r : ℕ} {c : Capacity n} {s t : V n} {a : Flux n}

def cutValue (c : Capacity n) (S : Finset (V n)) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, atCell c u v

def Lower (c : Capacity n) (s t : V n) (k : ℕ) :=
  ∀ S : Finset (V n), s ∈ S → t ∉ S → k ≤ cutValue c S

theorem internal_zero (ha : Feasible c s t r a) (S : Finset (V n)) :
    ∑ u ∈ S, ∑ v ∈ S, atCell a u v = 0 := by
  have he : ∑ u ∈ S, ∑ v ∈ S, atCell a u v = -(∑ u ∈ S, ∑ v ∈ S, atCell a u v) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun v _ => ha.skew v u
  omega

theorem flux_cut (ha : Feasible c s t r a) (S : Finset (V n)) (hs : s ∈ S) (ht : t ∉ S) :
    ∑ u ∈ S, ∑ v ∈ Sᶜ, atCell a u v = (r:ℤ) := by
  calc
    _ = ∑ u ∈ S, ∑ v, atCell a u v := by
      conv_lhs => rw [← zero_add (∑ u ∈ S, ∑ v ∈ Sᶜ, atCell a u v),← internal_zero ha S,
        ← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_add_sum_compl S (atCell a u)
    _ = _ := by
      simp only [ha.balance,← mul_sum,sum_sub_distrib]
      simp [point,hs,ht]

theorem value_cast (c : Capacity n) (S : Finset (V n)) :
    (cutValue c S:ℤ) = ∑ u ∈ S, ∑ v ∈ Sᶜ, (↑(atCell c u v) : ℤ) := by
  simp [cutValue]

theorem lower_of_flow (ha : Feasible c s t r a) : Lower c s t r := by
  intro S hs ht
  apply Int.ofNat_le.mp
  rw [← flux_cut ha S hs ht,value_cast]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => ha.cap u v

theorem cut_of_stuck (ha : Feasible c s t r a)
    (h : find (residual c a) t s = none) :
    let S := separator (residual c a) t
    s ∈ S ∧ t ∉ S ∧ cutValue c S = r := by
  obtain ⟨hs,ht,hsep⟩ := no_route _ _ _ h
  refine ⟨hs,ht,?_⟩
  apply Int.ofNat_inj.mp
  rw [value_cast,← flux_cut ha _ hs ht]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  apply le_antisymm _ (ha.cap u v)
  exact le_of_not_gt (fun hlt => hsep u hu v (mem_compl.mp hv) (decide_eq_true hlt))

end LightEFTSpanners.Flow
