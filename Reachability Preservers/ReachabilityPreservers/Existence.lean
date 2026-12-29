import ReachabilityPreservers.FlowComplete
namespace ReachabilityPreservers

namespace FM
open Finset
open scoped Classical

/-- One elimination step. The recurrence allows rapid growth. -/
theorem project_size {I : Type*} (S : Finset (Row I)) (i : I) :
    (project i S).card ≤ S.card + S.card * S.card := by
  unfold project
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_filter_le _ _)
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
end FM

namespace Cert
open MDGC Rounding
variable {V : Type*} [LinearOrder V] [Fintype V] {b : ℕ}
theorem flow_iff (G Q : Graph V) (d : ℕ) (x : LP V) :
    (∃ z, flowCheck G Q d x z = true) ↔ x.Optimal G Q d := by
  refine ⟨fun ⟨_,e⟩ => flow_optimal e,fun h => ?_⟩
  obtain ⟨y,z,k⟩ := Network.flow_complete ⟨_,h.1⟩
  have o := flow_optimal k
  simp only [flowCheck,Bool.and_eq_true,primal_iff,decide_eq_true_eq] at k ⊢
  refine ⟨z,⟨h.1,k.1.2⟩,?_⟩
  have e : (x.cost G:ℚ)*y.scale = (y.cost G:ℚ)*x.scale := by
    exact_mod_cast le_antisymm (h.2 _ o.1) (o.2 _ h.1)
  rw [k.2,mul_right_comm (z.amount Q)] at e
  exact mul_right_cancel₀ (Nat.cast_pos.mpr o.1.positive).ne' e

omit [Fintype V] in
theorem tree_iff (U t : MDGC.Tree V) (Q : Graph V) :
    (∃ z, treeCheck U t Q z = true) ↔ Optimal U t Q := by
  refine ⟨fun ⟨_,e⟩ => tree_optimal e,fun h => ?_⟩
  obtain ⟨y,z,k⟩ := tree_complete ⟨_,h.1⟩
  have o := tree_optimal k
  simp only [treeCheck,Bool.and_eq_true,treePrimal_iff,decide_eq_true_eq] at k ⊢
  exact ⟨z,h.1,k.2.1,(le_antisymm (h.2 _ o.1) (o.2 _ h.1)).trans k.2.2⟩


theorem every (G P : Graph V) (h : ℕ) : ∃ s, audit G P h s = true := by
  choose flows prices flow using fun Q => Network.flow_exists G Q (Density.depth (Fintype.card V))
  have all (Q : Graph V) (r : V) : ∃ y z, treeAccept (pattern G r h) y Q z = true := by
    have a := tree_exists (pattern G r h) Q
    rw [pattern,shape,fixed,fixed] at a
    exact a
  choose trees splits root using all
  refine ⟨⟨flows,prices,trees,splits⟩,audit_iff.mpr (fun Q _ _ => ?_)⟩
  rw [checkAt,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨flow Q,root Q⟩

/-- One submission works for every confidence parameter and every optimum. -/
theorem existence [Nonempty V] (G P : Graph V) (hn : 2 ≤ Fintype.card V) (hb : 0 < b) :
    ∃ s, audit G P (3*b) s = true ∧ ∀ (c : ℕ) (H : Graph V), SteinerOptimal G P H →
    let n := Fintype.card V
    let Z := Joint.law G P c (smallLaw G P s.flows (family s.trees (3*b)) c)
    0 < Z.card ∧ (∀ A ∈ Z, Preserves G A P) ∧
    n^c * (Z.filter fun A =>
      coefficient b (Joint.excess (MDGC.constant (3*b) c b (overhead (3*b))) b c) *
        n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card := by
  obtain ⟨s,e⟩ := every G P (3*b)
  exact ⟨s,e,fun c _ opt => certified hn hb c (audit_iff.mp e) opt⟩
end Cert
end ReachabilityPreservers
