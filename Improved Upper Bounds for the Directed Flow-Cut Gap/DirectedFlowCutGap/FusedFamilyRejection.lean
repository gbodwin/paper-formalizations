import DirectedFlowCutGap.FusedFamilyCount

/-! Jump into the physical bounded draw with two aliases to the same
binary word. Retain the exact ordered requests through the index projection. -/
namespace DirectedFlowCutGap.FusedFamilyRejection
open ImmutableReferenceSimulation BinaryArithmetic
open BooleanTableRead (BoolList)
open PhysicalBoundedDrawProgram (outcome instructions)
open FusedFamilyProgram (program state drawLabel draw_slots chain)
open StoredFamilyProgram (Spine)

abbrev result (n : ℕ) (tape : Bits) := outcome n.bits n.size tape

theorem index_width (bound : Bits) (fuel : ℕ) (tape : Bits) :
    (outcome bound fuel tape).index.length ≤ bound.length := by
  induction fuel generalizing tape with
  | zero => simp [outcome]
  | succ k ih =>
    rw [outcome]
    dsimp only
    split
    · exact ih _
    · exact (PhysicalFairWordProgram.digits_length _ _).le

theorem reject {heap : NaturalHeap} {a p : ℕ} {xs : List ℕ}
    (spine : Spine heap a xs) (word : BoolList heap p xs.length.bits) (tape : Bits) :
    let got := result xs.length tape
    ∃ ext key pair, Spine (heap++ext) a xs ∧ BoolList (heap++ext) key got.index ∧
      NaturalRun program (instructions xs.length.bits xs.length.size tape+3)
        (state heap p p a 0 tape 42) (got.requests.map Event.request)
        (state (heap++ext) key a a pair got.suffix 153) := by
  have trials := PackedBooleanConstructor.boolList_spine word
  rw [Nat.size_eq_bits_len] at trials
  let r : Registers ℕ := ⟨p,p,a,0⟩
  obtain ⟨ext,pair,⟨key,tag,edge,selected,_⟩,run⟩ :=
    PhysicalBoundedDrawProgram.natural_draw (r:=r) word trials tape
  let h := heap++ext
  let got := result xs.length tape
  have lifted := ReferenceProgramLabels.run drawLabel PhysicalBoundedDrawProgram.program program draw_slots run
  have body : NaturalRun program (instructions xs.length.bits xs.length.size tape+1)
      (state heap p p a 0 tape 42) (got.requests.map Event.request)
      (state h p p a pair got.suffix 43) := lifted
  have field : tickNatural program (state h p p a pair got.suffix 43) =
      some ⟨state h key p a pair got.suffix 104,[],0⟩ := by
    change h[pair]? = some (.pair key tag) at edge
    change (match h[pair]? with
      | some (.pair x _) => some (⟨state h x p a pair got.suffix 104,[],0⟩ : Result ℕ 169)
      | _ => none) = _
    rw [edge]
  have move : tickNatural program (state h key p a pair got.suffix 104) =
      some ⟨state h key a a pair got.suffix 153,[],0⟩ := rfl
  have extra := NaturalRun.step field (NaturalRun.step move (NaturalRun.done _))
  refine ⟨ext,key,pair,StoredFamilyProgram.extend spine ext,selected,?_⟩
  simpa only [List.append_nil,Nat.add_assoc] using chain body extra

end DirectedFlowCutGap.FusedFamilyRejection
