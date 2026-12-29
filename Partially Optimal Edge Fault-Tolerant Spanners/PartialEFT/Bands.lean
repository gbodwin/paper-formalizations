import PartialEFT.Galleries
namespace PartialEFT.Suzuki.Wilson
abbrev Index := Fin 26
/-- Basis labels ordered as in the finite tests, moving the base flag first.
a-4, c-4, a-3, a-2, a-1, a0, a1, a2, a3, a4, b-4, b-3, b-2, b-1, b0, b1, b2, b3, b4, c-3, c-2, c-1, c1, c2, c3, c4
The two zero weights form a block. -/
def mirror (b : Bool) (j : Index) : Index :=
  let a : List Index := if b then
    [0, 19, 2, 7, 6, 5, 4, 3, 8, 9, 11, 10, 13, 12, 14, 16, 15, 18, 17, 1, 22, 23, 20, 21, 25, 24]
  else
    [1, 0, 20, 19, 22, 5, 21, 24, 23, 25, 10, 12, 11, 15, 14, 13, 17, 16, 18, 3, 2, 6, 4, 8, 7, 9]
  a.getD j.val 0

/-- Allowed off-diagonal entries, with column first. -/
def entries (b : Bool) : List (Index × Index) :=
  if b then
    [(4, 3), (6, 3), (6, 4), (6, 5), (7, 3), (7, 5), (7, 6), (10, 1), (11, 1), (11, 10), (13, 12), (13, 22), (14, 4), (16, 15), (16, 23), (17, 24), (18, 17), (18, 24), (19, 1), (19, 11), (20, 12), (21, 15), (22, 12), (22, 20), (23, 15), (23, 21), (25, 18), (25, 24)]
  else
    [(1, 0), (2, 19), (3, 2), (3, 19), (3, 20), (4, 22), (5, 13), (8, 7), (9, 25), (12, 11), (15, 13), (15, 14), (17, 16), (20, 19), (21, 6), (23, 7), (24, 7), (24, 8), (24, 23)]

/-- Pullbacks of the three nested coordinate subspaces along the path. -/
def row : ℕ → List ℕ
  | 0 => [1, 1, 3, 3, 5, 5, 5, 5, 5, 7, 3, 3, 3, 5, 5, 5, 7, 7, 7, 3, 3, 5, 5, 5, 5, 7]
  | 1 => [1, 1, 3, 3, 5, 5, 5, 5, 5, 7, 3, 3, 3, 5, 5, 5, 7, 7, 7, 3, 3, 5, 5, 5, 5, 7]
  | 2 => [1, 3, 3, 5, 5, 5, 5, 3, 5, 7, 3, 3, 5, 3, 5, 7, 5, 7, 7, 1, 5, 5, 3, 5, 7, 5]
  | 3 => [3, 1, 5, 1, 3, 5, 5, 7, 5, 5, 3, 5, 3, 7, 5, 3, 7, 5, 7, 5, 3, 5, 5, 5, 3, 7]
  | 4 => [3, 5, 5, 7, 5, 5, 3, 1, 5, 5, 5, 3, 7, 3, 5, 7, 3, 7, 5, 1, 5, 5, 3, 5, 7, 3]
  | 5 => [5, 3, 5, 1, 3, 5, 5, 7, 5, 3, 5, 7, 3, 7, 5, 3, 7, 3, 5, 7, 5, 3, 5, 5, 1, 5]
  | 6 => [5, 7, 5, 7, 5, 5, 3, 1, 5, 3, 7, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 5, 5, 3, 5, 1]
  | 7 => [7, 5, 5, 3, 5, 5, 5, 5, 3, 1, 7, 7, 5, 7, 5, 3, 5, 3, 3, 7, 5, 3, 5, 5, 1, 3]
  | 8 => [7, 7, 5, 5, 5, 5, 5, 3, 3, 1, 7, 7, 7, 5, 5, 5, 3, 3, 3, 5, 5, 5, 5, 3, 3, 1]
  | _ => []

def wt (i : ℕ) (j : Index) := (row i).getD j.val 0
def after (i : ℕ) := if i=0 ∨ i=8 then i else i+1

theorem base_band : ∀ j : Index, wt 0 j ≤ 1 ↔ j.val < 2 := by decide

theorem root_table : ∀ i : Fin 9, ∀ e ∈ entries (oddSide i.val),
    wt i.val e.2 ≤ wt i.val e.1 := by decide +kernel

theorem mirror_table : ∀ i : Fin 9, ∀ j : Index,
    wt i.val (mirror (oddSide i.val) j) = wt (after i.val) j ∧
    wt (after i.val) (mirror (oddSide i.val) j) = wt i.val j := by decide

theorem zero_block : ∀ i : Fin 9, wt i.val 5 = wt i.val 14 := by decide

def indexHeight (b : Bool) (a c : ℕ) :=
  if b then (if a ≤ 1 then 1 else if a ≤ 3 then 3 else if a ≤ 5 then 5 else 7)
  else if a ≤ 1 ∧ c ≤ 1 then 0 else if a ≤ 1 ∨ c ≤ 1 then 2 else
    if a ≤ 3 ∨ c ≤ 3 then 4 else if a ≤ 5 ∨ c ≤ 5 then 6 else 8

theorem path_table : ∀ i : Fin 9,
    indexHeight (oddSide i.val) (wt i.val 0) (wt i.val 1) = i.val := by decide

end PartialEFT.Suzuki.Wilson
