import Spanning.SubsetTail
import Spanning.Sparse
import Spanning.Groups

namespace Spanning.Scan
open Color Finset Multi Sampling
variable {n l j i : ℕ} {G : Graph (Vertex n)} {S : Finset (Vertex n)}

theorem band_indices (G : Graph (Vertex n)) (S : Finset (Vertex n)) :
    (indices S (deg G)).card ≤ Nat.clog 2 n + 1 := by
  apply le_trans _ (card_range (Nat.clog 2 n+1)).le
  apply card_le_card
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  have d : deg G v ≤ n := by simpa [Vertex,deg,nb] using card_le_univ (nb G v)
  apply mem_range.mpr
  apply Nat.log_lt_of_lt_pow (mem_filter.mp hv).2
  have t := d.trans (Nat.le_pow_clog (by decide : 1 < 2) n)
  have p := Nat.two_pow_pos (Nat.clog 2 n)
  rw [pow_succ];omega

theorem full_index (hi : i ∈ indices S (deg G)) : i ∈ indices univ (deg G) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)

theorem marked_group (G : Graph (Vertex n)) (F : Finset ℕ) (w : Vertex n → ℕ) (i : ℕ) :
    groups (chosen F w) (deg G) i = marked (groups univ (deg G) i) F w := by
  ext v
  simp [groups,support,chosen,marked,and_assoc,and_comm]

theorem band_values (hi : i ∈ indices univ (deg G)) :
    2^(i+1) ≤ 2*n ∧ (groups univ (deg G) i).card * 2^(i+1) ≤ 2*volume G := by
  obtain ⟨⟨v,hv⟩,_,hi⟩ := band_of_index hi
  have d : deg G v ≤ n := by simpa [Vertex,deg,nb] using card_le_univ (nb G v)
  refine ⟨(hi v hv).1.trans (Nat.mul_le_mul_left _ d),?_⟩
  calc
    _ = ∑ _ ∈ groups univ (deg G) i, 2^(i+1) := by simp
    _ ≤ ∑ x ∈ groups univ (deg G) i, 2*deg G x := sum_le_sum fun x hx => (hi x hx).1
    _ ≤ ∑ x, 2*deg G x := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← mul_sum,volume]

theorem band_volume (hi : i ∈ indices S (deg G)) :
    total (groups S (deg G) i) (deg G) ≤ (groups S (deg G) i).card * 2^(i+1) := by
  obtain ⟨_,_,b⟩ := band_of_index hi
  unfold total
  simpa using (sum_le_sum (s := groups S (deg G) i) fun v hv => (b v hv).2.le)

end Spanning.Scan
