import Spanning.RankColor
import Spanning.CPUWord

namespace Spanning.Shuffle
open Random Memory.CPU
variable {A : Type} {d j w : ℕ}

/-- Cost of generating ranks from the finite tape, excluding the
continuation's own deterministic work. -/
def decodeRanks : {d : ℕ} → Seed j w d → Code A → Memory.CPU.Task (Option A)
| _,_,.stop x => ⟨x,1⟩
| 0,_,.ask _ _ _ => ⟨none,1⟩
| _+1,z,.ask m _ next =>
  let a := decode m (z 0)
  match a.val with
  | none => ⟨none,a.steps+6⟩
  | some i =>
    let b := decodeRanks (fun x => z x.succ) (next i)
    ⟨b.val,a.steps+6+b.steps⟩

def effort (j w : ℕ) := 7*w+12+j*(7*w+11)

theorem rank_steps (z : Seed j w d) (p : Code A) :
    (decodeRanks z p).val = Random.fixed z p ∧
      (decodeRanks z p).steps ≤ d*effort j w + 1 := by
  induction d generalizing p with
  | zero =>
    cases p <;> simp [decodeRanks,Random.fixed]
  | succ d ih =>
    cases p with
    | stop x => simp [decodeRanks,Random.fixed]
    | ask m pos next =>
      have a := decode_spec m (z 0)
      rw [decodeRanks,Random.fixed,Nat.succ_mul,← a.1]
      cases h : (decode m (z 0)).val with
      | none =>
        simp only [Option.bind_none]
        refine ⟨trivial,?_⟩
        unfold effort
        omega
      | some i =>
        have t := ih (fun x => z x.succ) (next i)
        simp only [Option.bind_some]
        refine ⟨t.1,?_⟩
        unfold effort at *
        omega

end Spanning.Shuffle
