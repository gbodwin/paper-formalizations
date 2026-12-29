import ShortLog
namespace ShortcutRAM.Fast
open GreedyShortcuts Pre Cache E Cmd Queue ShortcutRAM.Dense
variable {c : Config} {m t u : Mem} {d i j k a l b : ℕ} {xs ys : List Pair} {x : Pair}

open PathBlocks PathFour
open PathOutput (count_le_size)

noncomputable def credit (x : Pair) := (PathOutput.path (height x.2) x.1 x.2).work
noncomputable def blockCredit (x : Pair) := 131072*credit x

theorem credit_children (a k b : ℕ) (hb : 0 < b) :
    pool credit (chunks a k b) =
      ∑ j ∈ Finset.range (PathBlocks.count k b),
        (PathOutput.path (height b) (a+PathBlocks.start b j) (PathBlocks.size k b j)).work := by
  let fn := fun j => (a+PathBlocks.start b j,PathBlocks.size k b j)
  have eq : pool credit (chunks a k b) =
      ∑ j ∈ Finset.range (PathBlocks.count k b),credit (fn j) := by
    rw [←List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    simp only [pool,chunks,fn,List.map_map,Function.comp_def]
  rw [eq]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [fn,credit]
  rw [same_path (height (PathBlocks.size k b j)) (height b) _ _ le_rfl
    (height_min ((block_bounds k j hb (Finset.mem_range.mp hj)).2.2.trans (height_spec b)))]

theorem split_credit (a k n : ℕ) (hk : 2 < k) :
    131072*k+pool blockCredit ((block n).children (a,k)) ≤ blockCredit (a,k) := by
  let b := Nat.clog 2 k
  have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
  have eq (xs : List Pair) : pool blockCredit xs = 131072*pool credit xs := by
    induction xs with
    | nil => simp [pool]
    | cons x xs ih =>
      simp only [pool,List.map_cons,List.sum_cons,Nat.mul_add] at *
      rw [ih];rfl
  rw [eq,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  change k + pool credit (chunks a k b) ≤ (PathOutput.path (height k) a k).work
  rw [credit_children a k b hb,height_clog hk,PathOutput.path,ite_eq_right (by omega : ¬k ≤ 2),
    PathOutput.logarithm_spec]
  have low : k ≤ (PathOutput.spokesAt a k b).work := by
    rw [PathOutput.spokesAt,PathOutput.loop_work];omega
  change _ ≤ 32+8*(b+1) + ((PathOutput.spokesAt a k b).work+
    ((PathOutput.median _ (b+1) 0 (2*PathBlocks.count k b)).work+
    (PathOutput.loop (PathBlocks.count k b) _).work+1)+1)+1
  rw [PathOutput.loop_work]
  unfold b at *;dsimp only
  omega

theorem median_payment (k : ℕ) (hk : 2 < k) :
    medianCredit (0,2*PathBlocks.count k (Nat.clog 2 k)) ≤ 49152*k := by
  let b := Nat.clog 2 k
  let l := PathBlocks.count k b
  have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
  have hb' : b < k := clog_lt_input hk
  have le : l ≤ k := count_le_size k hb
  have prod : l*b ≤ k+b := count_mul_upper _ _
  have log : Nat.clog 2 (2*l) ≤ b+1 := by
    have pow : k ≤ 2^b := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ];omega
  have := Nat.mul_le_mul_left (2*l) log
  change 8192*(2*l*Nat.clog 2 (2*l)) ≤ _
  nlinarith
end ShortcutRAM.Fast
