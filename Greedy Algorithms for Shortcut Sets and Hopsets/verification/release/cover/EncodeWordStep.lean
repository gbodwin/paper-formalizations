import WordRAM.Logic
import MinCostFlow.Statement.Problem

/-! The machine emitter for one canonical signed field of a packed
solver request, with its sign and magnitude already available. -/
namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM MinCostFlow

private def outputAt (i : ℕ) : Expr := .bin .add (.reg 0) (.const i)

/-- Registers zero, one and two hold the destination, magnitude and
sign. Return the next destination after the canonical words. -/
def encodeIntWord : Stmt :=
  .seq (.store (.reg 0) (.reg 2))
    (.cond (.reg 1)
      (.seq (.store (outputAt 1) (.const 1))
        (.seq (.store (outputAt 2) (.reg 1)) (.ret (outputAt 3))))
      (.seq (.store (outputAt 1) (.const 0)) (.ret (outputAt 2))))

/-- The bounded field is written byte for word in the external format.
Zero emits two words and a nonzero magnitude emits three. The cost
includes all instruction branches, the writes, and the returned pointer. -/
theorem encodeIntWord_runs {w width dest : ℕ} {host : Program} {bits : ℕ → Bool} {start : State} (z : ℤ)
    (hDest : start.regs 0 = dest) (hMag : start.regs 1 = z.natAbs)
    (hSign : start.regs 2 = if z < 0 then 1 else 0)
    (hWord : z.natAbs < 2^w) (hLimb : z.natAbs < 2^width)
    (hBuffer : dest+(encodeInt width z).length < 2^w) :
    ∃ finish cost, Runs w host bits encodeIntWord start (.returned (dest+(encodeInt width z).length))
        finish cost ∧ ListAt finish.mem dest (encodeInt width z) ∧
      (∀ i, i < dest ∨ dest+(encodeInt width z).length ≤ i → finish.mem i = start.mem i) ∧
      finish.pos = start.pos ∧ (∀ x ∈ encodeInt width z, x < 2^w) ∧
      cost = (if z.natAbs = 0 then 16 else 22) := by
  let sign : ℕ := if z < 0 then 1 else 0
  have hSign' : start.regs 2 = sign := hSign
  have hSignSmall : sign ≤ 1 := by unfold sign; split <;> decide
  by_cases hz : z.natAbs = 0
  · have hWords : encodeInt width z = [sign,0] := by simp [encodeInt,sign,hz]
    have hB : dest+2 < 2^w := by simpa only [hWords,List.length_cons,List.length_nil] using hBuffer
    have hOne : 1 < 2^w := by omega
    have hTwo : 2 < 2^w := by omega
    have hFirst : dest+1 < 2^w := by omega
    let finish := { start with mem := Function.update (Function.update start.mem dest sign) (dest+1) 0 }
    rw [hWords]
    refine ⟨finish,16,?_,?_,?_,rfl,?_,by simp [hz]⟩
    · refine ⟨6,?_⟩
      simp [encodeIntWord,outputAt,exec,Expr.eval,Expr.size,BinOp.eval,hDest,hMag,hSign',hz,hOne,hTwo,
        hFirst,hB,finish]
    · intro i hi
      simp only [List.length_cons,List.length_nil] at hi
      have hCases : i = 0 ∨ i = 1 := by omega
      rcases hCases with rfl | rfl <;> simp [finish]
    · intro i hi
      simp only [List.length_cons,List.length_nil] at hi
      exact (Function.update_of_ne (by omega : i ≠ dest+1) _ _).trans
        (Function.update_of_ne (by omega : i ≠ dest) _ _)
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · have hWords : encodeInt width z = [sign,1,z.natAbs] := by
      simp [encodeInt,sign,Nat.digits_of_lt _ _ hz hLimb]
    have hB : dest+3 < 2^w := by simpa only [hWords,List.length_cons,List.length_nil] using hBuffer
    have hOne : 1 < 2^w := by omega
    have hTwo : 2 < 2^w := by omega
    have hThree : 3 < 2^w := by omega
    have hFirst : dest+1 < 2^w := by omega
    have hSecond : dest+2 < 2^w := by omega
    let finish := {start with mem := Function.update (Function.update
      (Function.update start.mem dest sign) (dest+1) 1) (dest+2) z.natAbs}
    rw [hWords]
    refine ⟨finish,22,?_,?_,?_,rfl,?_,by simp [hz]⟩
    · refine ⟨6,?_⟩
      simp [encodeIntWord,outputAt,exec,Expr.eval,Expr.size,BinOp.eval,hDest,hMag,hSign',hz,hOne,hTwo,
        hThree,hFirst,hSecond,hB,finish]
    · intro i hi
      simp only [List.length_cons,List.length_nil] at hi
      have hCases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hCases with rfl | rfl | rfl <;> simp [finish]
    · intro i hi
      simp only [List.length_cons,List.length_nil] at hi
      exact (Function.update_of_ne (by omega : i ≠ dest+2) _ _).trans
        ((Function.update_of_ne (by omega : i ≠ dest+1) _ _).trans
          (Function.update_of_ne (by omega : i ≠ dest) _ _))
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega

end GreedyShortcuts.ChainCoverFlow.WordCodec
