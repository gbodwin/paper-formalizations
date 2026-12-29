import PartGraph
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
def weak (o : Weak.Port α) :=
  prepare ▷▷ expand ▷▷ storeInput.carry Store ▷▷ stage ▷▷ pick ▷▷ Branch.finish o
def weakCost (n b U : ℕ) :=
  Box.join (price n b) (Box.join (expandCost n b) (Box.join (storeCost n (Calib.width n b))
    (Box.join (stageCost n b) (Box.join (pickTime n b) (Branch.duration n b U)))))
theorem weakT [NeZero n] (ho : Weak.Interface o q (Calib.bits n b) U)
    (ha : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let Y := Occ.literal (Equiv.refl _) q U A false C ε
    ∃ y, (weak o).Runs (weakCost n b U) (source b A C ε) y ∧ produced (Calib.width n b) Y y := by
  intro Y
  obtain ⟨y,t,p⟩ := Branch.finalT ho ha hc he
  exact ⟨y,(prepareT A hc he).seqT ((expandT ha hc he).seqT (((storeT A hc he).keep _).seqT
    ((stageT he n _ _).seqT ((pickT ha hc he _).seqT t)))),p⟩
theorem weakFee (n b U : ℕ) : weakCost n b U = weakCost n b 0 + n*U := by
  unfold weakCost Box.join Branch.duration Branch.budget
  ring
end GraphRegularity.Gate.Trial.Partition
