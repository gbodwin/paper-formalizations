import Spanning.CenterBands

namespace Spanning.Scan
open Color Finset Multi Sampling
variable {n l j i : ℕ} {G : Graph (Vertex n)} {w : Vertex n → ℕ}

def overfull (G : Graph (Vertex n)) (l j : ℕ) :=
  (indices univ (deg G)).biUnion fun i => overflow (groups univ (deg G) i) l j

theorem overfull_tail (G : Graph (Vertex n)) (lp : 0 < l) (jp : 0 < j) :
    2^j*(overfull G l j).card ≤ (Nat.clog 2 n+1)*(colors n l).card := by
  exact (finite_union _ _ (fun _ _ => subset_tail _ lp jp)).trans
    (Nat.mul_le_mul_right _ (band_indices G univ))

theorem one_band (jp : 0 < j) (hw : w ∈ colors n l) (ok : w ∉ overfull G l j)
    (hi : i ∈ indices (chosen (excluded l j) w) (deg G)) :
    l * total (groups (chosen (excluded l j) w) (deg G) i) (deg G) ≤
      16*j*volume G + 4*j*l*n := by
  let S := groups univ (deg G) i
  let a := (marked S (excluded l j) w).card
  have small : a ≤ limit S.card (2*j) l + j := by
    by_contra! big
    exact ok (mem_biUnion.mpr ⟨i,full_index hi,mem_filter.mpr ⟨hw,big.le⟩⟩)
  have cap : l*a ≤ 8*j*S.card + 2*j*l := by
    have e := (Nat.mul_le_mul_right l small)
    rw [Nat.add_mul] at e
    have u := limit_le S.card (2*j) l
    have t := Nat.le_mul_of_pos_left l jp
    rw [Nat.mul_comm l]
    linarith
  obtain ⟨d,c⟩ := band_values (full_index hi)
  apply (Nat.mul_le_mul_left _ (band_volume hi)).trans
  rw [marked_group,← Nat.mul_assoc]
  calc
    _ ≤ (8*j*S.card + 2*j*l) * 2^(i+1) := Nat.mul_le_mul_right _ cap
    _ = 8*j*(S.card * 2^(i+1)) + 2*j*l * 2^(i+1) := by ring
    _ ≤ 8*j*(2*volume G) + 2*j*l*(2*n) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ c) (Nat.mul_le_mul_left _ d)
    _ = _ := by ring

def centerReads (G : Graph (Vertex n)) (l j : ℕ) (w : Vertex n → ℕ) :=
  total (chosen (excluded l j) w) (deg G)

/-- Upper tail on the actual number of list entries traversed by the
center-first branch. This avoids division by a random center count. -/
theorem center_reads (jp : 0 < j) (hw : w ∈ colors n l) (ok : w ∉ overfull G l j) :
    l * centerReads G l j w ≤ (Nat.clog 2 n + 1)*(16*j*volume G + 4*j*l*n) := by
  let S := chosen (excluded l j) w
  rw [centerReads,← weights,mul_sum]
  apply le_trans _ (Nat.mul_le_mul_right _ (band_indices G S))
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s := indices S (deg G)) (fun _ hi => one_band jp hw ok hi)

end Spanning.Scan
