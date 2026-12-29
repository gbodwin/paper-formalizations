import Spanning.Fixed
import Spanning.Cache

namespace Spanning.Random.Port
variable {n j w d : ℕ} {A : Type}

def tree : {d : ℕ} → Seed j w d → Port n A → Tree n (Option A) d
| _, _, halt x => .done x
| 0, _, coin _ _ _ => .done none
| 0, _, listAt _ _ _ _ => .done none
| _+1, a, coin m _ next =>
  match choose m (a 0) with
  | none => .done none
  | some k => pad (tree (fun i => a i.succ) (next k))
| _+1, a, listAt x m _ next =>
  match choose m (a 0) with
  | none => .done none
  | some k => .call (.entry x k) fun z => tree (fun i => a i.succ) (next (pair x z))

theorem tree_eq (I : Input n) (a : Seed j w d) (p : Port n A) :
    ((tree a p).run I).1 = fixed a (eval I p) := by
  induction d generalizing p with
  | zero => cases p <;> rfl
  | succ d ih =>
    cases p with
    | halt x => rfl
    | coin m h next =>
      rw [tree,eval,fixed]
      cases choose m (a 0) with
      | none => rfl
      | some k => rw [pad_eq]; exact ih _ _
    | listAt x m h next =>
      rw [tree,eval,fixed]
      cases choose m (a 0) with
      | none => rfl
      | some k => rw [Tree.run]; exact ih _ _

end Spanning.Random.Port
