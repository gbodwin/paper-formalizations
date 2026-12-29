import GateProduct
namespace GraphRegularity.Gate

def cycles (k l : ℕ) := k*(2*l+6) + 2*k^2 + l + 2

theorem drain (a y : Tape) :
    Trace mulStep (y.length+1) (.outer [] a y) (.out a) := by
  induction y with
  | nil => exact .cons rfl (.refl _)
  | cons _ _ ih => exact .cons rfl ih

theorem endBit (x : Tape) (b : Bool) :
    val (x ++ [b]) = val x + 2^x.length*b.toNat := by
  induction x with
  | nil => simp [val]
  | cons i x ih => simp only [List.cons_append,val,List.length_cons,ih,pow_succ]; ring

theorem roundTrace (b : Bool) (xs a y : Tape) (e : y.length = a.length+1) :
    ∃ z : Tape, z.length = a.length+2 ∧
      val z = 2*val a + b.toNat * val y ∧
      Trace mulStep (2*a.length+6) (.outer (b::xs) a y)
        (.outer xs z ((y ++ [false]) ++ [false])) := by
  obtain ⟨z,hz,v,t⟩ := addTrace b false xs (false::a) y [] [] e.symm
  simp only [List.append_nil,List.length_cons] at hz t
  have u := backTrace xs z.reverse (false::y.reverse) [] [false] (by simp [e,hz])
  simp only [List.reverse_reverse,List.append_nil,List.reverse_cons,List.length_reverse] at u
  refine ⟨z,hz,by simpa [val] using v,?_⟩
  rw [show 2*a.length+6 = (a.length+1+1 + (z.length+1))+1 by omega]
  exact .cons rfl (t.trans u)

theorem outerTrace (x a y : Tape) (e : y.length = a.length+1) :
    ∃ z : Tape, z.length = a.length+2*x.length ∧
      val z = 2^x.length*val a + val x.reverse * val y ∧
      Trace mulStep (cycles x.length a.length) (.outer x a y) (.out z) := by
  induction x generalizing a y with
  | nil =>
    refine ⟨a,by simp,by simp [val],?_⟩
    rw [List.length_nil,show cycles 0 a.length = y.length+1 from ?_]
    · exact drain a y
    · simp [cycles,e]
  | cons b x ih =>
    obtain ⟨w,hw,v,t⟩ := roundTrace b x a y e
    obtain ⟨z,hz,f,u⟩ := ih w ((y ++ [false]) ++ [false]) (by simp [hw,e])
    refine ⟨z,by rw [List.length_cons]; omega,?_,?_⟩
    · rw [f,v,shiftPad,shiftPad,List.reverse_cons,endBit,List.length_reverse,List.length_cons,pow_succ]
      ring
    · rw [List.length_cons,show cycles (x.length+1) a.length =
        2*a.length+6 + cycles x.length w.length by rw [hw]; unfold cycles; ring]
      exact t.trans u

def mulBudget (w : ℕ) := 4*w^2+8*w+3
theorem product (x y : Tape) (w : ℕ) (a : x.length = w) (b : y.length = w) :
    ∃ z : Tape, z.length = 3*w ∧ val z = val x.reverse * val y.reverse ∧
      Trace mulStep (mulBudget w) (startMul x y) (.out z) := by
  have t := prepTrace x y [] [false]
  rw [List.append_nil,b] at t
  obtain ⟨z,hz,v,u⟩ := outerTrace x (List.replicate w false) (y.reverse ++ [false])
    (by simp [b])
  have zero (k : ℕ) : val (List.replicate k false) = 0 := by
    induction k <;> simp [List.replicate_succ,val, *]
  simp only [List.length_replicate,a] at hz u
  refine ⟨z,by omega,by simpa [zero,shiftPad] using v,?_⟩
  rw [show mulBudget w = w+1 + cycles w w by unfold mulBudget cycles; ring]
  exact t.trans u
end GraphRegularity.Gate
