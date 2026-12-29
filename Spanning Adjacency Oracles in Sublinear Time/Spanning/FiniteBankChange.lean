import Spanning.FiniteBankJoin

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds CPU
variable {n L R b f : ℕ} {H : RAM.Heap}

def changeCells (s : Cells n L) (d : Vertex n → ℕ)
    (o : Order n) (b : ℕ) (H : RAM.Heap) (e : Option (Edge n)) :
    CPU.Task (Cells n L × RAM.Heap) :=
  match e with
  | none =>
    let a := view o.base s
    let r := refillCells L a d o (incr L b)
    ⟨(r,H),1+(1+(resetCost L a d o (incr L b)+0))⟩
  | some x =>
    let lo := power L b
    let z := mergeCells o.base s d lo (plus lo lo) x
    let t := path L H x
    ⟨(z.val,t.val),1+(1+(1+(z.steps+(t.steps+0))))⟩

theorem change_view (h : Limits n L R) (o : Order n) (s : Cells n L)
    (z : Safe (view o.base s) H b L (f+1)) (I : Input n)
    (yes : b < L) {e : Option (Edge n)} (ok : Retained (view o.base s) b e) :
    let t := changeCells s I.degree o b H e
    let r := maintain L (view o.base s) I.degree o b H e
    (view o.base t.val.1,t.val.2) = r.val ∧ t.steps = r.steps := by
  rw [← change_eq h z I o yes ok]
  cases e with
  | none =>
    have tag : Tags L (view o.base s) := fun x => ((fields z (space h)).2.2.2 x).2
    simp only [changeCells,Register.change,incr_eq (space h) yes,refill_view h tag I o yes,reset_cost]
    exact ⟨trivial,trivial⟩
  | some x =>
    let lo := power L b
    obtain ⟨v,c⟩ := merge_view h o.base s z I lo (plus lo lo) x
    exact ⟨congrArg (fun a => (a,(path L H x).val)) v,
      congrArg (fun k : ℕ => 1+(1+(1+(k+((path L H x).steps+0))))) c⟩

end Spanning.Memory.Register
