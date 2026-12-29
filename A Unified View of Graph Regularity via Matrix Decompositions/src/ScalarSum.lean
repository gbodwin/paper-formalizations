import ScalarBits
import GateMultiply
namespace GraphRegularity.Gate.Mag
theorem magnitude (l : Tape) : val l < 2^l.length := by
  induction l with
  | nil => exact Nat.one_pos
  | cons b l ih => rw [val,List.length_cons,pow_succ]; cases b <;> simp <;> omega

def init (a b : Tape) := State.loop a b false false false [] [] []
def time (n : ℕ) := n+1+(n+1+1+1)

theorem combine (i j : Bool) (a b : Tape) (h : b.length = a.length) :
    ∃ (s : Bool) (v : Tape), v.length = a.length+1 ∧
      signed s (val v) = signed i (val a) + signed j (val b) ∧
      Trace (step i j) (time a.length) (init a b) (.done s v) := by
  obtain ⟨C,D,E,U,V,Z,hu,hv,hz,p,q,r,t⟩ := loopT i j a b h false false false [] [] []
  simp only [Bool.toNat_false,add_zero,List.append_nil] at p q r t
  by_cases e : i = j
  · subst j
    have z := cleanT i i i (C::U.reverse) (false::V.reverse) (false::Z.reverse) []
      (by simp [hu,hv]) (by simp [hu,hz])
    rw [List.length_cons,List.length_reverse,hu,List.append_nil,List.reverse_cons,List.reverse_reverse] at z
    refine ⟨i,U ++ [C],by simp [hu],?_,t.trans (.cons (by simp [step]) z)⟩
    rw [endBit,hu,p]
    cases i <;> simp [signed,add_comm]
  cases d : D with
  | false =>
    have z := cleanT i j i (false::V.reverse) (C::U.reverse) (false::Z.reverse) []
      (by simp [hu,hv]) (by simp [hv,hz])
    rw [List.length_cons,List.length_reverse,hv,List.append_nil,List.reverse_cons,List.reverse_reverse] at z
    refine ⟨i,V ++ [false],by simp [hv],?_,t.trans (.cons (by simp [step,e,d]) z)⟩
    rw [shiftPad]
    simp [d] at q
    cases i <;> cases j <;> simp [signed] at e ⊢ <;> omega
  | true =>
    have z := cleanT i j j (false::Z.reverse) (C::U.reverse) (false::V.reverse) []
      (by simp [hu,hz]) (by simp [hv,hz])
    rw [List.length_cons,List.length_reverse,hz,List.append_nil,List.reverse_cons,List.reverse_reverse] at z
    refine ⟨j,Z ++ [false],by simp [hz],?_,t.trans (.cons (by simp [step,e,d]) z)⟩
    rw [shiftPad]
    have m := magnitude V
    rw [hv] at m
    simp [d] at q
    have l := magnitude Z
    rw [hz] at l
    cases E <;> simp at r <;> cases i <;> cases j <;> simp [signed] at e ⊢ <;> omega
end GraphRegularity.Gate.Mag
