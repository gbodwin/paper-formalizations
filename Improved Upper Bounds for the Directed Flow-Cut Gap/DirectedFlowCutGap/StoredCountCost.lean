import DirectedFlowCutGap.StoredCountScan

/-! Exact amortization of the stored increment trace. The number of set
bits accounts for carry propagation. Width changes account for the special
nil branch and the single new high digit. -/
namespace DirectedFlowCutGap.StoredCountCost
open BinaryArithmetic BinaryLengthProgram
open BinaryIncrementProgram (steps cells)

def ones : Bits → ℕ
  | [] => 0
  | false::bs => ones bs
  | true::bs => ones bs+1

theorem increment_balance (bs : Bits) :
    let after := (increment true bs).1
    steps bs + 8*ones after + 2*after.length = 15 + 8*ones bs + 2*bs.length ∧
    cells bs + 2*ones after + bs.length = 4 + 2*ones bs + after.length := by
  induction bs with
  | nil => decide
  | cons bit bs ih =>
    cases bit <;> simp only [increment,steps,cells,ones,List.length_cons] at * <;>
      constructor <;> omega

theorem scan_balance (n : ℕ) (bs : Bits) :
    let out := countWord n bs
    scanSteps n bs + 8*ones out + 2*out.length = 21*n+1+8*ones bs+2*bs.length ∧
    scanCells n bs + 2*ones out + bs.length = 4*n+2*ones bs+out.length := by
  induction n generalizing bs with
  | zero =>
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step := increment_balance bs
    have tail := ih (increment true bs).1
    simp only [countWord,scanSteps,scanCells] at step tail ⊢
    constructor <;> omega

theorem normalized {bs : Bits} (normal : Normal bs) : Normal (increment true bs).1 := by
  induction normal with
  | nil => exact .digit .nil (fun _ => rfl)
  | @digit bit rest normal _ ih =>
    cases bit with
    | false => exact .digit normal (fun _ => rfl)
    | true =>
      refine .digit ih ?_
      intro empty
      have positive := (increment_spec true rest).1
      simp [empty,value] at positive

theorem canonical (n : ℕ) : countWord n [] = n.bits := by
  have ok : Normal (countWord n []) := by
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [BinarySizeProgram.countWord_succ]
      exact normalized ih
  have eq : value (countWord n []) = n := by simpa [value] using (countWord_spec n []).1
  exact (normal_bits ok).symm.trans (congrArg Nat.bits eq)

theorem exact_cost (n : ℕ) :
    scanSteps n [] + 8*ones n.bits + 2*n.size = 21*n+1 ∧
    scanCells n [] + 2*ones n.bits = 4*n+n.size := by
  simpa only [canonical,Nat.size_eq_bits_len,ones,List.length_nil,mul_zero,add_zero] using scan_balance n []

def instructions (n : ℕ) := scanSteps n [] + scanSteps n.size [] + 7
def records (n : ℕ) := 2+scanCells n []+scanCells n.size []

theorem linear (n : ℕ) :
    instructions n ≤ 21*n+19*n.size+9 ∧ records n ≤ 4*n+5*n.size+n.size.size+2 := by
  have first := exact_cost n
  have second := exact_cost n.size
  unfold instructions records
  constructor <;> omega

end DirectedFlowCutGap.StoredCountCost
