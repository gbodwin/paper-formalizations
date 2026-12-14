import OnlineReachabilityPreservers.QuaySlots

/-! The first and last occupied blocks are unavailable for different
reasons. A departure cannot be in the first block. A landing cannot
be in the last block, even if that block is incomplete. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Quay
open River Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

def blocks (d W : ℕ) := if d = 0 then 0 else (d-1)/W+1

def bill (d W : ℕ) :=
  let b := blocks d W
  (b-2)+(b-1)+b

theorem place (h : x ∈ rows i) :
    (rows i).idxOf x/W < blocks (rows i).length W := by
  have lt := List.idxOf_lt_length_iff.mpr h
  rw [blocks,ite_eq_right (by omega)]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

theorem first (h : Crossing rows W i x) : 1 ≤ (rows i).idxOf x/W := by
  obtain ⟨_,_,_,_,_,lt⟩ := h
  exact lt_of_le_of_lt (Nat.zero_le _) lt

theorem last (h : Landing rows W x i) :
    (rows i).idxOf x/W < blocks (rows i).length W - 1 := by
  obtain ⟨u,_,_,_,step,lt,_⟩ := h
  have := place (W := W) step.2.1
  omega

theorem middle (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8) (W : ℕ) :
    ∃ A : Fin p → Finset (Fin n), (∀ i, A i ⊆ (rows i).toFinset) ∧
      BridgeFree (Before (marked rows W A)) 8 ∧
      (∑ i, (A i).card) = overlap rows W ∧
      ∀ i, ∀ x ∈ A i, 1 ≤ (rows i).idxOf x/W ∧
        (rows i).idxOf x/W < blocks (rows i).length W - 1 := by
  classical
  let A (i : Fin p) := univ.filter fun x => i ∈ both rows W x
  have mem (i x) (h : x ∈ A i) : i ∈ column rows W x ∧ Landing rows W x i :=
    mem_filter.mp (mem_filter.mp h).2
  refine ⟨A,fun i x h => List.mem_toFinset.mpr (mem_column.mp (mem i x h).1).1,
    Fjord.split ss meet safe free ?_,?_,fun i x h =>
      ⟨first (mem_column.mp (mem i x h).1).2,last (mem i x h).2⟩⟩
  · intro j s t st
    exact ⟨(mem_column.mp (mem _ _ (mem_marked.mp st.2.1).2.2).1).2,
      (mem _ _ (mem_marked.mp st.1).2.2).2⟩
  simp only [A,card_filter]
  rw [sum_comm]
  simp [overlap]

end OnlineReachabilityPreservers.Quay
