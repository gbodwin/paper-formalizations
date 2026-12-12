import DirectedFlowCutGap.AddressedQuadraticGraphSearch

open scoped NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded)
open RationalEdgeThresholds (Weights)

private def half : Fraction := ⟨[true],[false,true],by decide⟩

private def quarter : Fraction := ⟨[true],[false,false,true],by decide⟩

private def chain (n : ℕ) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def constantWeights (n : ℕ) (q : Fraction) : Weights n :=
  Vector.replicate n (Vector.replicate n q)

private theorem constantFits {n width : ℕ} {q : Fraction} (h : StoredBounded q width)
    (s t : Fin n) : StoredBounded (constantWeights n q)[s.val][t.val] width := by
  simpa only [constantWeights,Vector.getElem_replicate] using h

def main : IO Unit := do
  let w := constantWeights 3 half
  let low := constantWeights 3 quarter
  let fit : StoredBounded half 3 := by unfold StoredBounded half; decide
  let lowFit : StoredBounded quarter 3 := by unfold StoredBounded quarter; decide
  let zero := AddressedQuadraticGraphSearch.run (chain 3) w [false] [true] (constantFits fit)
  let belowUnit := AddressedQuadraticGraphSearch.run (chain 3) low [true] [false,true] (constantFits lowFit)
  let noSpan := AddressedQuadraticGraphSearch.run (chain 3) w [true] [true] (constantFits fit)
  let emptyCorridor := AddressedQuadraticGraphSearch.run (chain 3) w [true] [false,true] (constantFits fit)
  unless !zero.1 && !belowUnit.1 && !noSpan.1 && !emptyCorridor.1 do
    throw (IO.userError "invalid factor, budget, span, or corridor passed")
  let budget := AddressedQuadraticGraphSearch.budget 3 2 3
  unless decide (zero.2 < belowUnit.2 ∧ belowUnit.2 < noSpan.2 ∧ noSpan.2 < emptyCorridor.2 ∧
      emptyCorridor.2 ≤ budget) do
    throw (IO.userError "reached guard charges or graph-search budget were incorrect")
  IO.println "PASS the charged graph guard derives the original total and accounts for four refusal paths"
