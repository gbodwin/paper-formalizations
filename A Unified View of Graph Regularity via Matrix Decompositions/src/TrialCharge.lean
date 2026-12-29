import TrialFull
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def calls (n : ℕ) := n^2 * Algorithmic.trials n * (n^2+2)
theorem askBill (n w U : ℕ) : askCost n w U = askCost n w 0 + U := by
  dsimp only [askCost,Box.join];ring
theorem inspectionBill (n w U : ℕ) : inspectRCost n w U = inspectRCost n w 0 + U := by
  dsimp only [inspectRCost,Box.join]
  rw [askBill n w U]
  ring
theorem beginBill (n w U r : ℕ) :
    beginCost n w U r = beginCost n w 0 r + (r+1)*U := by
  dsimp only [beginCost,rowsCost,rowCost,testRCost,Box.repeatTime,Box.join]
  rw [inspectionBill n w U]
  ring
theorem retryBill (n b j r U : ℕ) :
    retryRCost n b j r U = retryRCost n b j r 0 + U := by
  dsimp only [retryRCost,penaltyCost,Box.join]
  rw [askBill _ _ U]
  ring
theorem passBill (n k κ U : ℕ) :
    passCost n k κ U = passCost n k κ 0 + (n^2+2)*U := by
  dsimp only [passCost,Box.join]
  rw [beginBill _ _ U,retryBill _ _ _ _ U]
  ring
theorem lengthBill (n k κ U : ℕ) :
    lengthTime n k κ U = lengthTime n k κ 0 + Algorithmic.trials n * (n^2+2)*U := by
  dsimp only [lengthTime,Box.searchCost,Box.join]
  rw [passBill n k κ U]
  ring
theorem bill (n k κ U : ℕ) :
    time n k κ U = time n k κ 0 + calls n * U := by
  dsimp only [time,searchTime,calls,Box.searchCost,Box.join]
  rw [lengthBill n k κ U]
  ring
end GraphRegularity.Gate.Trial
