import Spanning.Chooser
import Spanning.PortTree

namespace Spanning.Random.Port
variable {n d j w : ℕ} {A : Type}

def adjoin (x : Option A × ℕ) (c : ℕ) := (x.1,x.2+c)

/-- Cost projection for the integer sampler only. Probes and the local
deterministic state transitions are measured separately. -/
def tally (I : Input n) : {d : ℕ} → Seed j w d → Port n A → Option A × ℕ
| _, _, halt y => (y,0)
| 0, _, coin _ _ _ => (none,0)
| 0, _, listAt _ _ _ _ => (none,0)
| _+1, a, coin m _ next =>
  let z := chooser m (a 0)
  match z.1 with
  | none => (none,z.2)
  | some k => adjoin (tally I (fun i => a i.succ) (next k)) z.2
| _+1, a, listAt x m _ next =>
  let z := chooser m (a 0)
  match z.1 with
  | none => (none,z.2)
  | some k => adjoin (tally I (fun i => a i.succ) (next (pair x (I.reply (.entry x k))))) z.2

theorem tally_eq (I : Input n) (a : Seed j w d) (p : Port n A) :
    (tally I a p).1 = ((tree a p).run I).1 ∧
    (tally I a p).2 ≤ d*(w+j*(3*w+2)) := by
  induction d generalizing p with
  | zero => cases p <;> exact ⟨rfl,Nat.zero_le _⟩
  | succ d ih =>
    rw [Nat.succ_mul]
    have cap (m) := (chooser_ok m (a 0)).2
    have sub (m) := (chooser_ok m (a 0)).1
    cases p with
    | halt => exact ⟨rfl,Nat.zero_le _⟩
    | coin m pos next =>
      simp only [tree,tally,sub m]
      cases choose m (a 0) with
      | none => exact ⟨rfl,(cap m).trans (Nat.le_add_left ..)⟩
      | some k =>
        have r := ih (fun i => a i.succ) (next k)
        rw [pad_eq]
        exact ⟨r.1,Nat.add_le_add r.2 (cap m)⟩
    | listAt x m pos next =>
      simp only [tree,tally,sub m]
      cases choose m (a 0) with
      | none => exact ⟨rfl,(cap m).trans (Nat.le_add_left ..)⟩
      | some k =>
        have r := ih (fun i => a i.succ) (next (pair x (I.reply (.entry x k))))
        exact ⟨r.1,Nat.add_le_add r.2 (cap m)⟩

end Spanning.Random.Port
