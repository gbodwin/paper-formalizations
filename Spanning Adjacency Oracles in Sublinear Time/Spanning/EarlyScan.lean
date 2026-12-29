import Spanning.ScanPrefix

namespace Spanning.Scan
open Color Multi Finset
variable {n j l : ℕ} {G : Graph (Vertex n)} {o : Rows n} {w : Vertex n → ℕ}

def untilCenter (F : Finset ℕ) (w : Vertex n → ℕ) :
    List (Vertex n) → Option (Vertex n) × ℕ
| [] => (none,0)
| u::us =>
  if w u ∉ F then (some u,1) else
    let t := untilCenter F w us
    (t.1,1+t.2)

theorem full_scan (F : Finset ℕ) (w : Vertex n → ℕ) (xs : List (Vertex n)) :
    (untilCenter F w xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [untilCenter,List.length_cons]
    split <;> dsimp only <;> omega

theorem early_scan (F : Finset ℕ) (w : Vertex n → ℕ) (xs : List (Vertex n))
    (hit : ∃ u ∈ xs.take l, w u ∉ F) :
    (untilCenter F w xs).2 ≤ l := by
  induction xs generalizing l with
  | nil => simp at hit
  | cons x xs ih =>
    cases l with
    | zero => simp at hit
    | succ l =>
      rw [untilCenter]
      split
      · exact Nat.succ_pos _
      · rename_i h
        have q := ih (l := l) (by
          obtain ⟨u,hu,e⟩ := hit
          rw [List.take_succ_cons,List.mem_cons] at hu
          rcases hu with rfl | mem
          · contradiction
          · exact ⟨u,mem,e⟩)
        exact Nat.add_le_add_left q 1 |>.trans_eq (Nat.add_comm ..)

theorem finds (F : Finset ℕ) (w : Vertex n → ℕ) (v : Vertex n)
    (xs : List (Vertex n)) (valid : ∀ x ∈ xs, Link G v x) :
    (untilCenter F w xs).1 = pick G F w v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have q := valid x List.mem_cons_self
    rw [untilCenter,pick]
    simp only [q,and_true]
    split
    · rfl
    · exact ih (fun u hu => valid u (List.mem_cons_of_mem _ hu))

def probeRows (o : Rows n) (l j : ℕ) (w : Vertex n → ℕ) (v : Vertex n) :=
  if w v ∉ excluded l j then (some v,0) else untilCenter (excluded l j) w (o v)

theorem probe_eq (perm : Shuffled G o) (l j : ℕ) (w : Vertex n → ℕ) (v : Vertex n) :
    (probeRows o l j w v).1 = first G o (excluded l j) w v := by
  rw [probeRows,first]
  split
  · rfl
  · apply finds
    exact fun x hx => (mem_filter.mp (mem_toList.mp ((perm v).mem_iff.mp hx))).2

theorem probe_short (hw : w ∈ colors n l) (ok : w ∉ late o l j) (v : Vertex n) :
    (probeRows o l j w v).2 ≤ l := by
  rw [probeRows]
  split
  · exact Nat.zero_le _
  · by_cases long : l ≤ (o v).length
    · exact early_scan _ _ _ (has_center hw ok long)
    · exact (full_scan ..).trans (le_of_not_ge long)

theorem row_reads (hw : w ∈ colors n l) (ok : w ∉ late o l j) :
    ∑ v, (probeRows o l j w v).2 ≤ n*l := by
  simpa [Vertex] using sum_le_sum (s := univ) fun v _ => probe_short hw ok v

end Spanning.Scan
