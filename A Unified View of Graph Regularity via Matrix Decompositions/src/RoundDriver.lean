import RoundIter
namespace GraphRegularity.Gate.Feed
open Occ Occ.Stack Machine Occ.Word
variable {n b : ℕ} [NeZero n] {A : MatrixQ n} {α : ℚ}
variable (q : OracleQ n) (U : ℕ) (mode : Bool)
variable (ha : WL.Sized b A) (hp : Cost.Bits b (α:ℝ))

include ha hp in
theorem iterations (i k : ℕ) :
    let c := RR.config q U mode A α
    let w := nextWidth n b + 1
    Within step (k*perStep n w)
      (current c w i (stream c w i k)) (current c w (i+k) []) := by
  intro c w
  induction k generalizing i with
  | zero => rw [zero_mul]; exact .exactT (.refl _)
  | succ k ih =>
    have a := move c w i (stream c w (i+1) k) rfl
      (fits_bits (scoreBound q U mode ha hp i)) (fits_bits (nextBits q U mode _ ha hp))
    rw [stream,Nat.succ_mul,add_comm (k*_),show i+(k+1) = i+1+k by omega]
    exact a.trans (ih _)

/-- This transducer consumes a stream of already computed mask rows
and scores, in successive query order. No unencoded partition or index
is consulted by the transition function. -/
theorem repeatWordMachine (k : ℕ) :
    let c := RR.config q U mode A α
    let w := nextWidth n b + 1
    let l := (repeatWord q U mode ha hp k).out
    (Trace.advance step)^[k*perStep n w+1]
      (.ready true (encodePart (first (Fin n))) (encodePart (first (Fin n)))
        (record w 0) (stream c w 0 k)) =
      .done (encodePart l.current) (encodePart l.best) (record w l.score) := by
  dsimp only
  rw [WL.Bill.exactOut]
  have h := iterations q U mode ha hp 0 k
  dsimp only at h
  rw [zero_add] at h
  exact (h.trans (.one rfl)).run rfl
end GraphRegularity.Gate.Feed
