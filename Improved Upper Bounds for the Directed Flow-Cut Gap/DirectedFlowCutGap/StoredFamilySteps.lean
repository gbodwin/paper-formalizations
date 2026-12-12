import DirectedFlowCutGap.StoredFamilyProgram

/-! Trace the two outcomes of a stored binary index test, keeping the
payload opaque and the rejected prefix of the list in the heap. -/
namespace DirectedFlowCutGap.StoredFamilySteps
open ImmutableReferenceSimulation PackedBooleanConstructor
open BooleanTableRead (BoolList)
open BinaryArithmetic
open BinaryPredecessorProgram (state)
open StoredFamilyProgram (program child join)

variable {w : Bits} {h : NaturalHeap} {a b x y : ℕ}

theorem test (word : BoolList h a w) (b c d : ℕ) (source : Bits) :
    NaturalRun program (BinaryZeroProgram.steps w + 4)
      (state h h.length a b c d [] source 48) []
      (state (h++[Cell.flag (isZero w).1]) (h.length+1) a b c h.length [] source
        (if (isZero w).1 then 53 else 50)) := by
  have first : tickNatural program (state h h.length a b c d [] source 48) =
      some ⟨state h h.length a b c d [⟨49,.r3,⟨a,b,c,d⟩⟩] source 7,[],0⟩ := by rfl
  have z := child (BinaryPredecessorProgram.zero_call word h.length b c d rfl
    ⟨a,b,c,d⟩ 49 [] source)
  have branch : tickNatural program
      (state (h++[Cell.flag (isZero w).1]) (h.length+1) a b c h.length [] source 49) =
      some ⟨state (h++[Cell.flag (isZero w).1]) (h.length+1) a b c h.length [] source
        (if (isZero w).1 then 53 else 50),[],0⟩ := by
    cases hz : (isZero w).1 <;> simp [program,tickNatural,state,Registers.get,tagBranch]
  have both := join (NaturalRun.step first z) (NaturalRun.step branch (NaturalRun.done _))
  exact both

theorem found (word : BoolList h a w) (edge : h[b]? = some (.pair x y))
    (c d : ℕ) (source : Bits) (zero : (isZero w).1 = true) :
    NaturalRun program (BinaryZeroProgram.steps w + 5)
      (state h h.length a b c d [] source 48) []
      (state (h++[Cell.flag true]) (h++[Cell.flag true]).length a b c x [] source 63) := by
  have z := test word b c d source
  simp only [zero,ite_true] at z
  have read : tickNatural program
      (state (h++[Cell.flag true]) (h.length+1) a b c h.length [] source 53) =
      some ⟨state (h++[Cell.flag true]) (h++[Cell.flag true]).length a b c x [] source 63,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set,lookup_extend edge [Cell.flag true]]
  have both := join z (NaturalRun.step read (NaturalRun.done _))
  exact both

theorem advance (word : BoolList h a w) (edge : h[b]? = some (.pair x y))
    (c d : ℕ) (source : Bits) (nz : (isZero w).1 = false) :
    ∃ ext root, ext.length = BinaryPredecessorProgram.cells w + 1 ∧
      BoolList (h++ext) root (predecessor w).1 ∧
      NaturalRun program (BinaryZeroProgram.steps w + BinaryPredecessorProgram.steps w + 7)
        (state h h.length a b c d [] source 48) []
        (state (h++ext) (h++ext).length root y c root [] source 48) := by
  have z := test word b c d source
  simp only [nz,Bool.false_eq_true,ite_false] at z
  let H := h++[Cell.flag false]
  have dense : h.length + 1 = H.length := by simp [H]
  obtain ⟨extra,root,len,pred,rep⟩ := BinaryPredecessorProgram.predecessor_return
    (boolList_extend word [Cell.flag false]) (h.length+1) b c h.length dense
    ⟨a,b,c,h.length⟩ 51 [] source
  have call : tickNatural program (state H (h.length+1) a b c h.length [] source 50) =
      some ⟨state H (h.length+1) a b c h.length [⟨51,.r3,⟨a,b,c,h.length⟩⟩] source 40,[],0⟩ := by rfl
  have copy : tickNatural program (state (H++extra) (h.length+1+extra.length) a b c root [] source 51) =
      some ⟨state (H++extra) (h.length+1+extra.length) root b c root [] source 52,[],0⟩ := by rfl
  have link := lookup_extend edge (Cell.flag false :: extra)
  have skip : tickNatural program (state (H++extra) (h.length+1+extra.length) root b c root [] source 52) =
      some ⟨state (H++extra) (H++extra).length root y c root [] source 48,[],0⟩ := by
    simp [tickNatural,program,state,Registers.get,Registers.set,H,link,Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  refine ⟨[Cell.flag false]++extra,root,by simp [len,Nat.add_comm],?_,?_⟩
  · rw [← List.append_assoc]
    exact rep
  · have run := join z (NaturalRun.step call (join (child pred)
      (.step copy (.step skip (.done _)))))
    rw [← List.append_assoc]
    convert run using 1
    omega

end DirectedFlowCutGap.StoredFamilySteps
