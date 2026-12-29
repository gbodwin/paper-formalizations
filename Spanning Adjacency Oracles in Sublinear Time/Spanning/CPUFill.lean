import Spanning.UpdateRow

namespace Spanning.Memory.CPU
open Sampling
variable {n L : ℕ}

/-- Bucket powers are passed as registers. -/
def check (a : Live (Vertex n)) (lo hi : ℕ) (x : Vertex n) : Task Bool := do
  let v ← load a.names x
  let c ← load a.table.count v
  let low ← lt c lo
  let high ← lt c hi
  if ← test low then pure false else pure high

theorem check_spec (a : Live (Vertex n)) (b : ℕ) (x : Vertex n) :
    (check a (2^b) (2^(b+1)) x).val = isHere a b x ∧
      (check a (2^b) (2^(b+1)) x).steps = 5 := by
  by_cases h : a.table.count (a.names x) < 2^b
  · simp [check,isHere,load,lt,test,h,not_le.mpr h]
  · simp [check,isHere,load,lt,test,h,le_of_not_gt h]

/-- Clear two header columns and two n-wide slot arrays per degree
group. Each array element costs an address calculation, store and loop
control. Out-of-range slots are mathematical defaults only. -/
def reset (L : ℕ) (base : Vertex n) : Task (Index (Vertex n)) :=
  ⟨fun _ => Packed.empty base,L*(12*n+5)+1⟩

def fillLoop (L : ℕ) (a : Live (Vertex n)) (base : Vertex n)
    (d : Vertex n → ℕ) (lo hi : ℕ) : List (Vertex n) → Task (Index (Vertex n))
| [] => reset L base
| x::xs => do
  let rows ← fillLoop L a base d lo hi xs
  iterate
  let yes ← check a lo hi x
  let keep ← test yes
  if keep then changeRow L true rows d x else pure rows

theorem fill_spec (a : Live (Vertex n)) (base : Vertex n)
    (d : Vertex n → ℕ) (small : ∀ x, d x < 2^L) (b : ℕ) (xs : List (Vertex n)) :
    let res := fillLoop L a base d (2^b) (2^(b+1)) xs
    res.val = fill a base d b xs ∧
      res.steps ≤ L*(12*n+5)+1+xs.length*(7*L+36) := by
  induction xs with
  | nil => exact ⟨rfl,by simp [fillLoop,reset]⟩
  | cons x xs ih =>
    dsimp only
    obtain ⟨eq,c⟩ := ih
    obtain ⟨ev,t⟩ := check_spec a b x
    obtain ⟨row,z⟩ := change_spec true (fill a base d b xs) d x (small x)
    simp only [fillLoop,fill,seq_val,seq_steps,iterate,test,eq,ev,t,
      List.length_cons,Nat.succ_mul xs.length]
    split
    · exact ⟨row,by omega⟩
    · simp only [ret_val,ret_steps]
      exact ⟨trivial,by omega⟩

theorem fill_cost (a : Live (Vertex n)) (o : Machine.Order n)
    (d : Vertex n → ℕ) (small : ∀ x, d x < 2^L) (b : ℕ) (hn : 2 ≤ n) :
    let res := fillLoop L a o.base d (2^b) (2^(b+1)) o.listed
    res.val = (refill a o.base d b o.listed).index ∧ res.steps ≤ 2*n*(12*L+19) := by
  obtain ⟨eq,le⟩ := fill_spec a o.base d small b o.listed
  have size : o.listed.length = n := by
    rw [← List.toFinset_card_of_nodup o.unique,o.all,Finset.card_univ,Fintype.card_fin]
  rw [size] at le
  exact ⟨eq,le.trans (by nlinarith)⟩

end Spanning.Memory.CPU
