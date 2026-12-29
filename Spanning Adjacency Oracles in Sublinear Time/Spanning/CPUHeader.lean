import Spanning.CPUFill

namespace Spanning.Memory.CPU
open Sampling Random
variable {n : ℕ}

/-- Prefix scan over the L weight cells. The row number is a loop
counter. If the previous mass is at most the ticket, replace the
candidate row number before adding the new mass. -/
def header (rows : Index (Vertex n)) (x : ℕ) : ℕ → Task Header
| 0 => do
  jump
  pure ⟨0,none,0⟩
| k+1 => do
  let a ← header rows x k
  let w ← load (weightsAt rows) k
  let small ← lt x a.mass
  let useOld ← test small
  let m ← add a.mass w
  iterate
  pure ⟨m,if useOld then a.bucket else some k,a.reads+1⟩

theorem header_spec (rows : Index (Vertex n)) (x L : ℕ) :
    (header rows x L).val = scan (weightsAt rows) x L ∧
      (header rows x L).steps = 7*L+1 := by
  induction L with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [header,scan,seq_val,seq_steps,ret_val,ret_steps,load,lt,test,
      add,iterate,ih.1,ih.2,decide_eq_true_eq]
    constructor
    · by_cases h : x < (scan (weightsAt rows) x k).mass
      · rw [ite_eq_left h,ite_eq_right (not_le.mpr h)]
      · rw [ite_eq_right h,ite_eq_left (le_of_not_gt h)]
    · omega

def multiplicity (a : Live (Vertex n)) (lo hi : ℕ) (e : Edge n) : Task ℕ := do
  let f ← check a lo hi e.1
  let g ← check a lo hi e.2
  let x ← test f
  let y ← test g
  add (if x then 1 else 0) (if y then 1 else 0)

theorem multiplicity_spec (a : Live (Vertex n)) (b : ℕ) (e : Edge n) :
    (multiplicity a (2^b) (2^(b+1)) e).val = countEnds (view a) b e ∧
      (multiplicity a (2^b) (2^(b+1)) e).steps = 13 := by
  simp only [multiplicity,seq_val,seq_steps,test,add,
    (check_spec a b e.1).1,(check_spec a b e.1).2,(check_spec a b e.2).1,(check_spec a b e.2).2]
  exact ⟨rfl,trivial⟩

def eligible (a : Live (Vertex n)) (lo hi : ℕ) (e : Edge n) : Task Bool := do
  let x ← load a.names e.1
  let y ← load a.names e.2
  let u ← load a.table.count x
  let v ← load a.table.count y
  let c ← (⟨min u v,1⟩ : Task ℕ)
  let diff ← (⟨decide (x ≠ y),1⟩ : Task Bool)
  let low ← lt c lo
  let high ← lt c hi
  let ok ← (⟨(!low) && high,2⟩ : Task Bool)
  (⟨diff && ok,1⟩ : Task Bool)

theorem eligible_spec (a : Live (Vertex n)) (b : ℕ) (e : Edge n) :
    (eligible a (2^b) (2^(b+1)) e).val = hit (view a) b e ∧
      (eligible a (2^b) (2^(b+1)) e).steps = 11 := by
  refine ⟨?_,rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp [eligible,load,lt,hit,useful,view,not_lt]

end Spanning.Memory.CPU
