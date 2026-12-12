import LightEFTSpanners.CorrectedLaminarBudget
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A family of separating cuts determines the support coordinates.
The signed owner matrix has the same kernel when rows at nodes with
zero credit are omitted. The token bound contradicts full column rank. -/
namespace LightEFTSpanners.HalfSupport
noncomputable section
open Finset
variable {U I : Type*} [Fintype I]
attribute [local instance] Classical.propDecidable

def Separates (a b : I → U) (L : Finset (Finset U)) :=
  ∀ d : I → ℚ, (∀ S ∈ L, row a b d S = 0) → ∀ i, d i = 0

def ownerMap (a b : I → U) (x : I → ℚ) (L : Finset (Finset U)) :
    (I → ℚ) →ₗ[ℚ] (↥(supported a b x L) → ℚ) where
  toFun d S := ∑ i, coeff L S.1 (a i) (b i) * d i
  map_add' d e := by
    funext S
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c d := by
    funext S
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

variable {a b : I → U} {x : I → ℚ} {L : Finset (Finset U)} [DecidableEq U]

theorem owner_injective (hl : Laminar L) (hx : Active x) (h : Separates a b L) :
    Function.Injective (ownerMap a b x L) := by
  intro d e he
  have hz : ownerMap a b x L (d-e) = 0 := by rw [map_sub,he,sub_self]
  have hsingle : ∀ T ∈ L, ∑ i, coeff L T (a i) (b i) * (d-e) i = 0 := by
    intro T ht
    by_cases hp : 0 < credit a b x L T
    · exact congrFun hz ⟨T,mem_filter.mpr ⟨ht,hp⟩⟩
    · exact sum_eq_zero fun i _ => by rw [coeff_of_inactive hx hp,zero_mul]
  have hr : ∀ S ∈ L, row a b (d-e) S = 0 := by
    intro S hs
    have hc : ∑ T ∈ below L S, ∑ i, coeff L T (a i) (b i) * (d-e) i = 0 :=
      sum_eq_zero fun T ht => hsingle T (mem_filter.mp ht).1
    rw [sum_comm] at hc
    simp only [← sum_mul,subtree_coeff hl hs] at hc
    exact hc
  exact sub_eq_zero.mp (funext (h (d-e) hr))

theorem laminar_half [Nonempty I] (hl : Laminar L) (h : Separates a b L)
    (hi : ∀ S ∈ L, Integral (row a b x S))
    (hc : ∀ S ∈ L, ∃ i, Cross S (a i) (b i)) (hx : ∀ i, 0 < x i) :
    ∃ i, 1 ≤ 2*x i := by
  by_contra! hn
  have ha : Active x := fun i => ⟨hx i,hn i⟩
  have hne : L.Nonempty := by
    by_contra he
    obtain ⟨i⟩ := ‹Nonempty I›
    exact one_ne_zero (h (fun _ => 1) (fun S hs => (he ⟨S,hs⟩).elim) i)
  have hlt := small_support hl ha hi hne hc
  have hb : Fintype.card I ≤ (supported a b x L).card := by
    simpa only [Module.finrank_pi,Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective (owner_injective hl ha h)
  exact not_lt_of_ge hb hlt

end
end LightEFTSpanners.HalfSupport
