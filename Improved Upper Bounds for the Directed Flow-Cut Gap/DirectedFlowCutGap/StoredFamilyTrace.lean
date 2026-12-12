import DirectedFlowCutGap.StoredFamilySteps

/-! Step and allocation bounds depend on the reached prefix, even when
the index has high padding zeroes. -/
namespace DirectedFlowCutGap.StoredFamilyTrace
open ImmutableReferenceSimulation
open BooleanTableRead (BoolList)
open BinaryArithmetic
open BinaryPredecessorProgram (state)
open StoredFamilyProgram (program Spine extend join)
open StoredFamilySteps (found advance)

def budget (count width : ℕ) := count*(28*width+41)
def space (count width : ℕ) := count*(3*width+5)

theorem access {w : Bits} {h : NaturalHeap} {a b p cap : ℕ} {xs : List ℕ}
    (word : BoolList h a w) (list : Spine h b xs)
    (within : xs[value w]? = some p) (width : w.length ≤ cap)
    (c d : ℕ) (source : Bits) :
    ∃ (steps : ℕ) (ext : NaturalHeap) (u v : ℕ), steps ≤ budget (value w + 1) cap ∧
      ext.length ≤ space (value w + 1) cap ∧
      NaturalRun program steps (state h h.length a b c d [] source 48) []
        (state (h++ext) (h++ext).length u v c p [] source 63) := by
  induction xs generalizing h a b w d with
  | nil => simp at within
  | cons x xs ih =>
    cases list with
    | @cons _ _ tail _ edge links =>
      have test := BinaryZeroProgram.steps_bound w
      cases hz : (isZero w).1 with
      | true =>
        have zero := (isZero_spec w).1.mp hz
        simp only [zero,List.getElem?_cons_zero,Option.some.injEq] at within
        subst p
        refine ⟨BinaryZeroProgram.steps w + 5,[Cell.flag true],a,b,?_,?_,found word edge c d source hz⟩
        · simp only [zero,budget,Nat.zero_add,Nat.one_mul]
          omega
        · simp [zero,space]
      | false =>
        have pos : 0 < value w := Nat.pos_of_ne_zero fun z =>
          (Bool.eq_false_iff.mp hz) ((isZero_spec w).1.mpr z)
        obtain ⟨ext,u,len,dec,run⟩ := advance word edge c d source hz
        have key := predecessor_spec w
        have seen : xs[value (predecessor w).1]? = some p := by
          rw [key.1]
          rw [← Nat.sub_add_cancel pos,List.getElem?_cons_succ] at within
          exact within
        have fits : (predecessor w).1.length ≤ cap := by
          rw [key.2.1]
          exact (Nat.size_le_size (Nat.sub_le ..)).trans ((trim_length w).symm.le.trans
            ((trim_spec w).2.2.1.trans width))
        obtain ⟨t,more,u',v',paid,size,rest⟩ := ih dec (extend links ext) seen fits u
        rw [key.1,Nat.sub_add_cancel pos] at paid size
        refine ⟨BinaryZeroProgram.steps w + BinaryPredecessorProgram.steps w + 7 + t,ext++more,u',v',?_,?_,?_⟩
        · have cost := BinaryPredecessorProgram.steps_bound w
          unfold BinaryPredecessorProgram.inputSteps at cost
          unfold budget at paid ⊢
          rw [Nat.succ_mul]
          omega
        · have cells := BinaryPredecessorProgram.cells_bound w
          unfold space at size ⊢
          rw [List.length_append,Nat.succ_mul]
          omega
        · rw [← List.append_assoc]
          exact join run rest

end DirectedFlowCutGap.StoredFamilyTrace
