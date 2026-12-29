import Spanning.PairTables

namespace Spanning.Prepare
open RAM PairSet Regular Finset
variable {n : ℕ} {G : Graph (Vertex n)} {m : Mode} {c : Vertex n → Vertex n}
  {d : Tables n} {r : Records (Vertex n)}

def consume (m : Mode) : Tables n → List (Edge n) → Memory.CPU.Task (Tables n)
| d, [] => ⟨d,1⟩
| d, e::es =>
  let t := keepOne m d e
  let u := consume m t.val es
  ⟨u.val,t.steps+5+u.steps⟩

theorem consume_time (m : Mode) (d : Tables n) (es : List (Edge n)) :
    (consume m d es).steps ≤ es.length*(60*height n+73)+1 := by
  induction es generalizing d with
  | nil => simp [consume]
  | cons e es ih =>
    rw [consume,List.length_cons,Nat.succ_mul es.length]
    have a := keep_cost m d e
    have b := ih (keepOne m d e).val
    dsimp only
    omega

theorem Represents.consume_all (h : Represents d c r) (s : Simple G)
    (es : List (Edge n)) (leg : ∀ e ∈ es, Link G e.1 e.2) :
    Represents (consume m d es).val c (es.foldl (record G m c) r) := by
  induction es generalizing d r with
  | nil => exact h
  | cons e es ih =>
    exact ih (h.step s (leg e List.mem_cons_self))
      (fun u hu => leg u (List.mem_cons_of_mem _ hu))

def starList (c : Vertex n → Vertex n) : List (Vertex n) → List (Edge n)
| [] => []
| x::xs => if x = c x then starList c xs else key x (c x) :: starList c xs

theorem star_mem (c : Vertex n → Vertex n) (xs : List (Vertex n)) (e : Edge n) :
    e ∈ starList c xs ↔ ∃ u ∈ xs, u ≠ c u ∧ e = key u (c u) := by
  induction xs with
  | nil => simp [starList]
  | cons x xs ih =>
    rw [starList]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    split
    · rename_i h
      exact ih.trans (or_iff_right (fun q => q.1 h)).symm
    · rename_i h
      rw [List.mem_cons,ih,and_iff_right h]

theorem star_length (c : Vertex n → Vertex n) (xs : List (Vertex n)) :
    (starList c xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [starList,List.length_cons]
    split
    · omega
    · exact Nat.succ_le_succ ih

end Spanning.Prepare
