import Spanning.LevelReached

namespace Spanning.Levels
open Shuffle Finset
variable {n k p j : ℕ} {I : Input n} {m : Vertex n → ℕ}

/-- Allow 64 operations per row and 16 per integer choice for loop
control, mark comparisons, storing the ranks and issuing continuations.
The setup charge covers degree reads, per-degree table loads, and
initializing the reusable identity permutation. -/
def overhead (I : Input n) (k : ℕ) (m : Vertex n → ℕ) :=
  160*n + 64*((k+1)*n) + 16*allocated I k m

noncomputable def finish (I : Input n) (p : ℕ) (m : Vertex n → ℕ)
    (u : Requests n) (x : InputData n k) : Memory.CPU.Task (Option (Index n)) :=
  match realize I p m x with
  | none => ⟨none,0⟩
  | some s =>
    let b := material s u
    ⟨some b.val,readCost I m x.2 + b.steps⟩

noncomputable def machine (I : Input n) (k j p : ℕ) (m : Vertex n → ℕ)
    (z : Toss I k j m) (u : Requests n) : Memory.CPU.Task (Option (Index n)) :=
  let g := generate I k j m z
  let b := match g.val with
  | none => (⟨none,0⟩ : Memory.CPU.Task (Option (Index n)))
  | some x => finish I p m u x
  ⟨b.val,g.steps+overhead I k m+b.steps⟩

def priceFactor (n j : ℕ) := effort j j + 282 + 36*Nat.clog 2 n

theorem machine_ok {z : Toss I k j m} {x : InputData n k} {a : Tape n k}
    (hn : 2 ≤ n) (drawn : (generate I k j m z).val = some x)
    (planEq : realize I p m x = some (plan I a))
    (cost : readCost I m x.2 ≤ workUnits I k m*(41+36*Nat.clog 2 n)) (u : Requests n) :
    let g := machine I k j p m z u
    let b := material (plan I a) u
    g.val = some b.val ∧ g.steps ≤ workUnits I k m*priceFactor n j + b.steps := by
  have a₁ : allocated I k m ≤ workUnits I k m := by
    have q := Nat.mul_le_mul_right n (Nat.le_succ k)
    unfold allocated workUnits
    rw [add_comm _ (k*n)]
    exact Nat.add_le_add_right q _
  have a₂ : (k+1)*n ≤ workUnits I k m := Nat.le_add_right _ _
  have a₃ : n ≤ workUnits I k m := (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans a₂
  have g : (generate I k j m z).steps ≤ workUnits I k m*effort j j+1 :=
    (rank_steps z _).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ a₁) _)
  simp only [machine,drawn,finish,planEq]
  refine ⟨trivial,?_⟩
  unfold priceFactor overhead
  linarith

end Spanning.Levels
