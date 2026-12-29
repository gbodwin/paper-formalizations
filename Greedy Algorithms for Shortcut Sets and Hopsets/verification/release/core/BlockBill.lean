import MedianQueue
namespace ShortcutRAM.Queue
open GreedyShortcuts PathOutput PathFour PathBlocks

def chunks (a m b : ℕ) := (List.range (count m b)).map (fun j => (a+start b j,size m b j))

def spoke (a m b : ℕ) (e : Pair) := ∃ j < count m b, ∃ t < size m b j,
    putEdge (a+start b j) (a+start b j+t) e ∨ putEdge (a+start b j+t) (a+last m b j) e

def block (n : ℕ) : Schedule where
  active x := decide (2 < x.2)
  charge x := x.2-1
  children x := chunks x.1 x.2 (Nat.clog 2 x.2)
  localEdge x e :=
    let b := Nat.clog 2 x.2
    let S := mid (fun i => x.1+endpoint x.2 b i)
    spoke x.1 x.2 b e ∨ S.run (2*n) (S.keep (0,2*count x.2 b)) e

theorem chunks_mem (a m b : ℕ) (x : Pair) :
    x ∈ chunks a m b ↔ ∃ j < count m b, (a+start b j,size m b j) = x := by simp [chunks]

theorem chunk_bill (a m b n : ℕ) (hb : 0 < b) :
    bill (block n) (chunks a m b) + count m b = m := by
  have eq : bill (block n) (chunks a m b) = ∑ j ∈ Finset.range (count m b), (size m b j - 1) := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    simp only [bill,chunks,List.map_map,Function.comp_def,block]
  rw [eq]
  calc
    _ = ∑ j ∈ Finset.range (count m b), (size m b j - 1 + 1) := by
      rw [Finset.sum_add_distrib]; simp
    _ = ∑ j ∈ Finset.range (count m b), size m b j := by
      apply Finset.sum_congr rfl
      intro j hj
      have := (block_bounds m j hb (Finset.mem_range.mp hj)).1
      unfold size; omega
    _ = m := sizes_sum m hb

theorem charge (a m n : ℕ) (hm : 2 < m) :
    bill (block n) (chunks a m (Nat.clog 2 m)) < m-1 := by
  have hb : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
  have low : 1 < count m (Nat.clog 2 m) := (index_iff m 1 hb).mpr
    (by rw [one_mul]; exact clog_lt_input hm)
  have := chunk_bill a m _ n hb
  omega

theorem same_path (d t a m : ℕ) (hd : height m ≤ d) (ht : height m ≤ t) :
    path d a m = path t a m := by
  induction d generalizing t a m with
  | zero =>
    have le : m ≤ 2 := (height_spec m).trans (by rw [show height m = 0 by omega];rfl)
    cases t with
    | zero => rfl
    | succ t => rw [path,path,ite_eq_left le]
  | succ d ih =>
    cases t with
    | zero =>
      have le : m ≤ 2 := (height_spec m).trans (by rw [show height m = 0 by omega];rfl)
      rw [path,path,ite_eq_left le]
    | succ t =>
      rw [path,path]
      by_cases hm : m ≤ 2
      · rw [ite_eq_left hm,ite_eq_left hm]
      rw [ite_eq_right hm,ite_eq_right hm,logarithm_spec]
      have hb : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
      rw [height_clog (by omega : 2 < m)] at hd ht
      have same (j : ℕ) :
          path d (a+start (Nat.clog 2 m) j) (size m (Nat.clog 2 m) j) =
          path t (a+start (Nat.clog 2 m) j) (size m (Nat.clog 2 m) j) := by
        have le : size m (Nat.clog 2 m) j ≤ Nat.clog 2 m := by
          unfold size stop start
          rw [Nat.succ_mul];omega
        have bound := height_min (le.trans (height_spec _))
        exact ih _ _ _ (by omega) (by omega)
      dsimp only
      rw [funext same]
end ShortcutRAM.Queue
