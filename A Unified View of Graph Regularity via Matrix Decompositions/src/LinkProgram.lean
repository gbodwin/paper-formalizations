import LinkDispatch
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
def program (o : Weak.Port α) (m b : Bool) := truncated o ▷▷ dispatch m b
def scale (n k κ : ℕ) := wd n (toleranceBits n k κ) κ
def charge (k κ U : ℕ) (v : Option (Machine.Record n)) :=
  Box.join (truncatedLocal n k κ + fastCalls n * U) (toll (scale n k κ) v)
theorem programT [NeZero n] (ho : port o q (toleranceBits n k κ) κ U)
    (he : Bits k (ε:ℝ)) (g : Fin n → Fin n → Bool) (m b : Bool) :
    (program o m b).Runs (charge k κ U (chosen g ε q κ U)) (raw k κ ε (graphQ g))
      (answer m g (Machine.select (graphQ g) ε q (order n) κ U m b).1) := by
  rw [←selectEq]
  exact (truncatedT ho (graphSize g k) he).seqT (dispatchT g ε q (toleranceBits n k κ) κ U m b)
end GraphRegularity.Gate.Trial.Handoff
