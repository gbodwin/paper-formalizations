import ScalarThree
namespace GraphRegularity.Gate.Raw
open Machine
def time (op : Op) (w : ℕ) :=
  match op with
  | .plus | .minus => three w+1
  | .mul | .div => two w+1

theorem price (op : Op) (w : ℕ) : time op w ≤ 12*w^2+34*w+24 := by
  have h : three w+1 = 12*w^2+34*w+24 := by
    unfold three Copy.time mulBudget Mag.time; ring
  have e : two w+1 = 8*w^2+16*w+9 := by unfold two mulBudget; ring
  cases op <;> simp only [time,h,e] <;> omega

def result (s : Bool) (p r : Tape) : Cell := (Mag.signed s (val p),val r)
theorem rawFormula (op : Op) {w : ℕ} {x y : ℚ}
    (hx : Fits w (rep x)) (hy : Fits w (rep y)) :
    ∃ (s : Bool) (p r : Tape), p.length ≤ 3*w+1 ∧ r.length = 3*w ∧
      result s p r = formula op x y ∧
      Trace step (time op w) (.input op (word w x) (word w y)) (.done s p r) := by
  obtain ⟨a,c⟩ := hx
  obtain ⟨b,d⟩ := hy
  simp only [rep] at a b c d
  let i := decide (x.num < 0)
  let j := decide (y.num < 0)
  cases op with
  | plus =>
    obtain ⟨s,p,r,l,k,v,u,t⟩ := triple _ _ _ _ _ i j a b c d
    exact ⟨s,p,r,l.le,k,by rw [result,v,u]; unfold i j; rw [magMul,magMul]; rfl,.cons rfl t⟩
  | minus =>
    obtain ⟨s,p,r,l,k,v,u,t⟩ := triple _ _ _ _ _ i (!j) a b c d
    refine ⟨s,p,r,l.le,k,?_,.cons rfl t⟩
    rw [result,v,u]
    unfold i j
    rw [magMul,magSub,← sub_eq_add_neg]; rfl
  | mul =>
    obtain ⟨p,r,l,k,v,u,t⟩ := dualT _ _ _ _ _ (xor i j) a b c d
    refine ⟨xor i j,p,r,by omega,k,?_,.cons rfl t⟩
    rw [result,v,u]
    unfold i j
    rw [xorMul,negIf_mul]; rfl
  | div =>
    obtain ⟨p,r,l,k,v,u,t⟩ := dualT _ _ _ _ _ (xor i j) a d b c
    refine ⟨xor i j,p,r,by omega,k,?_,.cons rfl t⟩
    rw [result,v,u]
    unfold i j
    rw [xorMul]; rfl

/-- The returned tapes describe the unreduced pair used by Machine.raw.
The interpretation via mkRat is a specification, including division by zero. -/
theorem execute (op : Op) {w : ℕ} {x y : ℚ} (hx : Fits w (rep x)) (hy : Fits w (rep y)) :
    ∃ (s : Bool) (p r : Tape),
      result s p r = (raw w op (rep x) (rep y)).1 ∧
      mkRat (Mag.signed s (val p)) (val r) = eval op x y ∧
      (Trace.advance step)^[12*w^2+34*w+24] (.input op (word w x) (word w y)) =
        .done s p r := by
  obtain ⟨s,p,r,_,_,e,t⟩ := rawFormula op hx hy
  refine ⟨s,p,r,e.trans (raw_spec op hx hy).1.symm,?_,((Within.exactT t).mono (price op w)).run rfl⟩
  change mkRat (result s p r).1 (result s p r).2 = _
  rw [e,value]
end GraphRegularity.Gate.Raw
