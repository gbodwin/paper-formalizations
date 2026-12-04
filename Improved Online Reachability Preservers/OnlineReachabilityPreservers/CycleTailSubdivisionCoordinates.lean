import OnlineReachabilityPreservers.HalfFiveCycleTailRows
import OnlineReachabilityPreservers.ThreeVertexSubdivisionPhases

/-! Finite coordinates for inserting three vertices into a consecutive edge. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

private def insertThreeAfterMap {n : ℕ} (atEdge : Fin n) : (Fin (n+1) ⊕ Fin 3) → Fin (n+4)
  | .inl x => ⟨if x.val ≤ atEdge.val then x.val else x.val+3, by
      have := x.isLt
      split <;> omega⟩
  | .inr x => ⟨atEdge.val+1+x.val, by have := atEdge.isLt; have := x.isLt; omega⟩

/-- Insert three new positions immediately after a consecutive edge's left endpoint. -/
noncomputable def insertThreeAfter {n : ℕ} (atEdge : Fin n) : (Fin (n+1) ⊕ Fin 3) ≃ Fin (n+4) :=
  Equiv.ofBijective (insertThreeAfterMap atEdge) (by
    constructor
    · intro x y equal
      have same := congrArg Fin.val equal
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          change (if x.val ≤ atEdge.val then x.val else x.val+3) =
            (if y.val ≤ atEdge.val then y.val else y.val+3) at same
          apply congrArg Sum.inl
          apply Fin.ext
          split at same <;> split at same <;> omega
        | inr y =>
          change (if x.val ≤ atEdge.val then x.val else x.val+3) =
            atEdge.val+1+y.val at same
          have := y.isLt
          split at same <;> omega
      | inr x =>
        cases y with
        | inl y =>
          change atEdge.val+1+x.val =
            (if y.val ≤ atEdge.val then y.val else y.val+3) at same
          have := x.isLt
          split at same <;> omega
        | inr y =>
          change atEdge.val+1+x.val = atEdge.val+1+y.val at same
          exact congrArg Sum.inr (Fin.ext (by omega))
    · intro x
      have xLt := x.isLt
      by_cases left : x.val ≤ atEdge.val
      · refine ⟨.inl ⟨x.val, by have := atEdge.isLt; omega⟩, Fin.ext ?_⟩
        exact ite_eq_left left
      by_cases inserted : x.val ≤ atEdge.val+3
      · refine ⟨.inr ⟨x.val-atEdge.val-1, by omega⟩, Fin.ext ?_⟩
        change atEdge.val+1+(x.val-atEdge.val-1) = x.val
        omega
      · refine ⟨.inl ⟨x.val-3, by omega⟩, Fin.ext ?_⟩
        change (if x.val-3 ≤ atEdge.val then x.val-3 else x.val-3+3) = x.val
        rw [ite_eq_right (by omega)]
        omega)

@[simp] theorem insertThreeAfter_old_val {n : ℕ} (atEdge : Fin n) (x : Fin (n+1)) :
    (insertThreeAfter atEdge (.inl x)).val = if x.val ≤ atEdge.val then x.val else x.val+3 := rfl

@[simp] theorem insertThreeAfter_new_val {n : ℕ} (atEdge : Fin n) (x : Fin 3) :
    (insertThreeAfter atEdge (.inr x)).val = atEdge.val+1+x.val := rfl

private theorem insertThreeAfter_attachment_pos {n : ℕ} (atEdge : Fin n)
    {attachment : Fin (n+1)} (positive : 0 < attachment.val) :
    0 < (insertThreeAfter atEdge (.inl attachment)).val := by
  rw [insertThreeAfter_old_val]
  split <;> omega

/-- A subdivision of a consecutive edge inserts three labels without
moving the closing edge relative to its two endpoints. -/
theorem cycleTailGraph_subdivision_coordinates {n : ℕ} (atEdge : Fin n)
    (attachment : Fin (n+1)) (nondegenerate : 2 ≤ attachment.val)
    (a b : Fin (n+1) ⊕ Fin 3) :
    (subdivideEdgeByThree (cycleTailGraph attachment (by omega))
      atEdge.castSucc atEdge.succ).Adj a b ↔
    (cycleTailGraph (n := n+3) (insertThreeAfter atEdge (.inl attachment))
      (insertThreeAfter_attachment_pos atEdge (by omega))).Adj
      (insertThreeAfter atEdge a) (insertThreeAfter atEdge b) := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp only [subdivideEdgeByThree, cycleTailGraph, insertThreeAfter_old_val,
        Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
      split <;> split <;> split <;> omega
    | inr b =>
      simp only [subdivideEdgeByThree, cycleTailGraph, insertThreeAfter_old_val,
        insertThreeAfter_new_val, Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
        show (2 : Fin 3).val = 2 from rfl]
      have bLt := b.isLt
      split <;> split <;> omega
  | inr a =>
    cases b with
    | inl b =>
      simp only [subdivideEdgeByThree, cycleTailGraph, insertThreeAfter_old_val,
        insertThreeAfter_new_val, Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
        show (2 : Fin 3).val = 2 from rfl]
      have aLt := a.isLt
      split <;> split <;> omega
    | inr b =>
      simp only [subdivideEdgeByThree, cycleTailGraph, insertThreeAfter_old_val,
        insertThreeAfter_new_val, Fin.ext_iff, Fin.val_zero, show (1 : Fin 3).val = 1 from rfl]
      have aLt := a.isLt
      have bLt := b.isLt
      omega

end OnlineReachabilityPreservers.SourceAudit
