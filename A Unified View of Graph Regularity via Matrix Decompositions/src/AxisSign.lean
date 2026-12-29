import AdaptiveClean
namespace GraphRegularity.Gate.Axis.Sign
open Machine
inductive State where
  | scan (s : Store) (nz : Bool)
  | done (neg nz : Bool)
def step : State → Option State
  | .scan (.inr (x,_)::s) b => some (.scan s (b || x))
  | .scan [.inl z] b => some (.done z b)
  | _ => none
theorem bits (w a d : ℕ) (b z : Bool) (ha : a < 2^w) :
    Trace step (w+1) (.scan (digits w a d ++ [.inl z]) b) (.done z (b || decide (a ≠ 0))) := by
  induction w generalizing a d b with
  | zero =>
    have e : a = 0 := by simpa using ha
    rw [e]; cases b <;> exact .cons rfl (.refl _)
  | succ w ih =>
    rw [pow_succ] at ha
    have q := ih (a/2) (d/2) (b || decide (a%2=1)) (by omega)
    rw [show ((b || decide (a%2=1)) || decide (a/2 ≠ 0)) =
      (b || decide (a ≠ 0)) by
        have e : a%2=1 ∨ a/2 ≠ 0 ↔ a ≠ 0 := by omega
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true,decide_eq_true_eq,or_assoc,e]] at q
    exact .cons rfl q

theorem read {w : ℕ} {x : ℚ} (h : Fits w (Machine.rep x)) :
    Trace step (w+1) (.scan (record w x) false) (.done (decide (x < 0)) (decide (x ≠ 0))) := by
  have u := bits w x.num.natAbs x.den false (decide (x.num < 0)) h.1
  simpa [record,Rat.num_neg,Rat.num_eq_zero] using u
end GraphRegularity.Gate.Axis.Sign
