import Spanning.LevelFetch

namespace Spanning.Levels
open Shuffle Finset
variable {n k : ℕ} {I : Input n} {v : Vertex n} {t : List ℕ}

/-- The scratch simulation reads ranks only. Sort positions before
dereferencing them so the emitted row follows the input list. -/
def decodeList (I : Input n) (v : Vertex n) (k : ℕ) (t : List ℕ) :
    Memory.CPU.Task (List (Vertex n)) :=
  let q := selected k t
  let s := radix 0 (Nat.clog 2 n) q.out
  ⟨s.val.filterMap (I.entry v),27*q.queries+8+s.steps+10*s.val.length⟩

theorem position_sub (b k : ℕ) (xs : List ℕ) :
    (positions b k xs).length ≤ xs.length := by
  have a : (positions b k xs).Nodup := (List.nodup_range' 1 (by decide)).filter _
  rw [← List.toFinset_card_of_nodup a]
  apply le_trans _ (List.toFinset_card_le xs)
  apply card_le_card
  intro i hi
  exact List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2)

theorem decode_list (h : t ∈ Shuffle.tapes I v) (k : ℕ) :
    let q := decodeList I v k t
    q.val = (I.neighbors v).filter (fun w => decide (w ∈ (sample I v k t).out.toFinset)) ∧
    q.steps ≤ 9+min k (I.degree v)*(41+36*Nat.clog 2 n) := by
  let xs := (selected k t).out
  obtain ⟨_,_,len,count,inside⟩ := selected_ok h k
  have d : I.degree v ≤ 2^Nat.clog 2 n := by
    rw [← Scan.degree_match]
    exact (show (nb I.graph v).card ≤ n by simpa [Vertex] using card_le_univ (nb I.graph v)).trans (Nat.le_pow_clog (by decide) _)
  have sortedAt := sorted (Nat.clog 2 n) 0 xs (by
    intro i hi
    exact ⟨Nat.zero_le _,by simpa using (inside i hi).trans_le d⟩)
  rw [shrink _ _ _ d inside] at sortedAt
  have out : (sample I v k t).out = xs.filterMap (I.entry v) :=
    (fetch (identity I v) h k).symm
  have a := radix_steps (Nat.clog 2 n) 0 xs
  have b := position_sub 0 (I.degree v) xs
  have c : xs.length = min k (I.degree v) := count
  rw [c] at a b
  unfold xs at *
  simp only [decodeList,sortedAt,len,out]
  refine ⟨fetch_pos (I.unique v) _,?_⟩
  linarith

theorem short_list (I : Input n) (v : Vertex n) (t : List ℕ) (k : ℕ) :
    decodeList I v k (t.take k) = decodeList I v k t := by
  simp only [decodeList,selected,List.take_take,min_self]

end Spanning.Levels
