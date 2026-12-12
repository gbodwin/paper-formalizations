import DirectedFlowCutGap.StoredFamilyMachine

/-! The addressed lookup takes fuel computed from the stored count and
index width. Physical work includes the halt and tape guard. -/
namespace DirectedFlowCutGap.StoredFamilyAddressed

open ImmutableReferenceSimulation ImmutableReferenceTerminal BinaryArithmetic
open AddressedCachedController (Machine Represents ExtentWithin)
open AddressedCachedRunBudget (paidLimit physicalLimit extentLimit)
open AddressedGuardedRun (execute)
open StoredFamilyMachine (Loaded ResultAt terminal)
open StoredFamilyProgram (program)
open StoredFamilyTrace (budget space)

def limit (H B P E count cap : ℕ) : ℕ :=
  let t := budget count cap
  paidLimit 64 H B P E t + 8*(t+1)+8

theorem realize {s : BitState 64} {H B E p cap : ℕ} {w : Bits} {xs : List ℕ}
    (bounded : s.Bounded H B) (ready : Loaded s w xs)
    (within : xs[value w]? = some p) (width : w.length ≤ cap)
    (initial : Machine 64) (related : Represents initial s) (extent : ExtentWithin initial E) :
    ∃ out last, Represents last out ∧
      (execute program (budget xs.length cap) initial).1 = some last ∧
      ResultAt s out p (space xs.length cap) ∧
      out.Bounded (H+budget xs.length cap) (B+budget xs.length cap) ∧
      (execute program (budget xs.length cap) initial).2 ≤
        limit H B initial.physical.records E xs.length cap ∧
      last.physical.records ≤ physicalLimit H B initial.physical.records E (budget xs.length cap) ∧
      ExtentWithin last (extentLimit H E (budget xs.length cap)+3*(H+budget xs.length cap)+11) := by
  have fits : value w + 1 ≤ xs.length := List.getElem?_eq_some_iff.mp within |>.choose
  obtain ⟨t,q,out,paid,r,halt,_,ans,tape,stack,pc,dense,ext,h,len⟩ :=
    terminal bounded ready within width
  have cost : t ≤ budget xs.length cap := paid.trans (Nat.mul_le_mul_right _ fits)
  rw [attempt_result] at halt
  obtain ⟨last,kept,same,_,work,cells,size⟩ :=
    AddressedGuardedRun.execute_spec r halt bounded initial related extent _ cost (by simp)
  refine ⟨out,last,kept,?_,⟨ans,tape,stack,pc,dense,ext,h,
    len.trans (Nat.mul_le_mul_right _ fits)⟩,(r.controlled bounded).1.mono (Nat.add_le_add_left cost _) (Nat.add_le_add_left cost _),
    work.trans ?_,cells.trans ?_,size.mono ?_⟩
  · simpa [GuardedReferenceExecution.requestCount] using same
  · unfold limit
    dsimp only
    gcongr
  · gcongr
  · gcongr

end DirectedFlowCutGap.StoredFamilyAddressed
