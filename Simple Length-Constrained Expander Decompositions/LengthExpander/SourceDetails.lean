import LengthExpander.ListDemands
import LengthExpander.Cuts

/-! Definition 2.8 and the counting claim for arbitrary tree matchings. -/
namespace LengthExpander.SourceDetails
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V]

noncomputable def separatedPart (G : SimpleGraph V) (w C : EdgeLength V)
    (b : ℝ) (D : Demand V) : Demand V :=
  fun u v => if Far G (applyCut w C b) b u v then D u v else 0

noncomputable def separatedVolume (G : SimpleGraph V) (w C : EdgeLength V)
    (b : ℝ) (D : Demand V) := demandSize (separatedPart G w C b D)

theorem full_separation_iff (G : SimpleGraph V) (w C : EdgeLength V)
    (b : ℝ) (D : Demand V) :
    separatedVolume G w C b D = demandSize D ↔
      ∀ u v, 0 < D u v → Far G (applyCut w C b) b u v := by
  let E := separatedPart G w C b D
  have hle : ∀ u v, E u v ≤ D u v := by
    intro u v
    unfold E separatedPart
    split <;> simp
  constructor
  · intro he u v hp
    by_contra hn
    have hs : demandSize E < demandSize D := by
      apply sum_lt_sum (fun i _ => sum_le_sum (fun j _ => hle i j))
      refine ⟨u,mem_univ _,sum_lt_sum (fun j _ => hle u j) ⟨v,mem_univ _,?_⟩⟩
      simpa [E,separatedPart,hn] using hp
    exact (ne_of_lt hs) he
  · intro h
    have he : E = D := by
      funext u v
      by_cases hp : 0 < D u v
      · simp [E,separatedPart,h u v hp]
      · simp [E,separatedPart,Nat.eq_zero_of_not_pos hp]
    exact congrArg demandSize he

noncomputable def augmentedChildren (C : V → Finset V) (v : V) : Finset V := by
  classical
  exact if (C v).card % 2 = 1 then insert v (C v) else C v

/-- Each matched pair is oriented once. -/
def TreeMatchings (C : V → Finset V) (M : V → List (V × V)) : Prop :=
  ∀ v, (pairEndpoints (M v)).Perm (augmentedChildren C v).toList

noncomputable def treeDemand (M : V → List (V × V)) : Demand V :=
  fun u v => ∑ x, listDemand (M x) u v

theorem tree_size (M : V → List (V × V)) :
    demandSize (treeDemand M) = ∑ x, (M x).length := by
  unfold demandSize treeDemand
  calc
    _ = ∑ u, ∑ x, ∑ v, listDemand (M x) u v := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, (M x).length := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => listDemand_size _

/-- A.4 for any family of child sets covering all vertices but the root. -/
theorem lemma_A4 (root : V) (C : V → Finset V) (M : V → List (V × V))
    (cover : ∀ v, v ≠ root → ∃ u, v ∈ C u) (hm : TreeMatchings C M) :
    Fintype.card V - 1 ≤ 2 * demandSize (treeDemand M) := by
  classical
  have hc : univ.erase root ⊆ univ.biUnion C := by
    intro v hv
    obtain ⟨u,hu⟩ := cover v (mem_erase.mp hv).1
    exact mem_biUnion.mpr ⟨u,mem_univ _,hu⟩
  have h := (card_le_card hc).trans card_biUnion_le
  rw [card_erase_of_mem (mem_univ _),card_univ] at h
  rw [tree_size,mul_sum]
  refine h.trans (sum_le_sum fun v _ => ?_)
  have he := (hm v).length_eq
  rw [pairEndpoints_length,length_toList] at he
  rw [he]
  apply card_le_card
  unfold augmentedChildren
  split <;> simp

/-- A.6 arithmetic conditional on exact distinct-edge counting. -/
theorem forest_mass {I : Type*} [Fintype I] (m d : I → ℕ) (M α : ℕ)
    (hα : 0 < α) (hm : M = ∑ i, m i) (hd : ∀ i, m i ≤ 2*d i) :
    (M:ℝ)/(4*α) ≤ (∑ i, (d i:ℝ))/(2*α) := by
  have hb : M ≤ 2 * ∑ i, d i := by
    rw [hm,mul_sum]
    exact sum_le_sum fun i _ => hd i
  have hb' : (M:ℝ) ≤ 2 * ∑ i, (d i:ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg α : (0:ℝ) ≤ α)]

end LengthExpander.SourceDetails
