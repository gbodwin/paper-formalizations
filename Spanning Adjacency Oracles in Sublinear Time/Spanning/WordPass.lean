import Spanning.StageHeader
import Spanning.StageTime
import Spanning.ShuffleSplit

/-! Reuse the base scalar header. Include the missing extraction pass
over its flags explicitly in the same setup fee. -/
namespace Spanning.Stage.Word
open Finset Multi Color Memory.CPU
variable {n : ℕ}

def times (a b : ℕ) : Memory.CPU.Task ℕ := ⟨a*b,1⟩
def either (x y : Bool) : Memory.CPU.Task Bool := ⟨x || y,1⟩

theorem list_sum {A : Type} [Fintype A] [DecidableEq A] (f : A → ℕ) :
    (univ.toList.map f).sum = ∑ a, f a := by
  rw [← List.sum_toFinset f (nodup_toList _),toList_toFinset]

/-- Scan the position bitmap. Emit the occupied indices as a list.
Each row incurs a load, a tag test, a possible cons and loop control. -/
def indices (flags : ℕ → Bool) : List (Positions n) → Memory.CPU.Task (List (Positions n))
  | [] => pure []
  | i::rest => do
    let xs ← indices flags rest
    let b ← load flags i.val
    let yes ← test b
    iterate
    (⟨if yes then i::xs else xs,1⟩ : Memory.CPU.Task (List (Positions n)))

theorem indices_spec (flags : ℕ → Bool) (xs : List (Positions n)) :
    (indices flags xs).val = xs.filter (fun i => flags i.val) ∧
    (indices flags xs).steps = 6*xs.length := by
  induction xs with
  | nil => simp [indices]
  | cons i xs ih =>
    simp only [indices,seq_val,seq_steps,load,test,iterate,ih.1,ih.2,
      List.length_cons,List.filter_cons]
    exact ⟨trivial,by omega⟩

def extract (I : Input n) (m : Mode) (old : ℕ → Bool) :=
  indices (n := n) (Start.run I m old).val.bits (List.finRange _)

theorem combined_fee (I : Input n) (m : Mode) (old : ℕ → Bool) :
    (Start.run I m old).steps + (extract I m old).steps ≤ setupFee n := by
  have time := (Start.width_run n).2
  have st := (Start.stats_scan I.degree _ (List.nodup_finRange n)).1
  rw [List.length_finRange] at st
  rw [extract,(indices_spec ..).2,List.length_finRange]
  simp only [Start.run,seq_steps,ret_steps,Start.cache_run,st,lt,test,add,
    (Start.count_prefix n m n).2,(Start.width_run n).1,Option.getD_some,
    (Start.flags_spec ..).1,setupFee,Vertex,Fintype.card_fin]
  nlinarith [Nat.zero_le (n*Nat.clog 2 n)]

end Spanning.Stage.Word
