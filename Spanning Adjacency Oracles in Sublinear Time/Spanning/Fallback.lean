import Spanning.JointThree

namespace Spanning.Color
open Finset
variable {n D C r : ℕ} {G : Graph (Vertex n)}

theorem input_card (upper : ∀ v, deg G v ≤ C*D) : G.card ≤ n*(C*D) := by
  let set := fun v => (nb G v).image (fun u => (v,u))
  have sub : G ⊆ univ.biUnion set := by
    intro e h
    exact mem_biUnion.mpr ⟨e.1,mem_univ _,mem_image.mpr
      ⟨e.2,mem_filter.mpr ⟨mem_univ _,Or.inl h⟩,rfl⟩⟩
  have per : ∀ v ∈ (univ : Finset (Vertex n)), 1*(set v).card ≤ C*D := by
    intro v _
    rw [one_mul]
    exact card_image_le.trans (upper v)
  have h := finite_union _ _ per
  rw [card_univ,Fintype.card_fin,one_mul] at h
  exact (card_le_card sub).trans h

theorem low_three (small : D^2 ≤ n) (upper : ∀ v, deg G v ≤ C*D)
    (b : r ≤ C*D) : Spanner G G 3 ∧ r*G.card ≤ C^2*n^2 := by
  constructor
  · apply spanner_of_edges Subset.rfl
    exact fun _ h => (Short.edge h).relax (by decide)
  · calc
      _ ≤ C*D*(n*(C*D)) := Nat.mul_le_mul b (input_card upper)
      _ = C^2*n*D^2 := by ring
      _ ≤ C^2*n*n := Nat.mul_le_mul_left _ small
      _ = _ := by ring

theorem failure_factor (hn : 1 < n) :
    n^22 * (n+1+n^2) ≤ 2^(25*Nat.clog 2 n) := by
  have small : n+1 ≤ n^2 := by
    rw [pow_two]
    exact le_trans (by omega : n+1 ≤ 2*n) (Nat.mul_le_mul_right n hn)
  have total : n+1+n^2 ≤ n^3 := by
    rw [show n^3 = n*n^2 by ring]
    exact le_trans (by omega : n+1+n^2 ≤ 2*n^2) (Nat.mul_le_mul_right _ hn)
  calc
    _ ≤ n^22*n^3 := Nat.mul_le_mul_left _ total
    _ = n^25 := by rw [← pow_add]
    _ ≤ (2^Nat.clog 2 n)^25 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul,Nat.mul_comm]

theorem three_whp (s : Simple G) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg G v) (upper : ∀ v, deg G v ≤ C*D) :
    (runs G D C r).Nonempty ∧
    n^22 * (exception3 G D C r).card ≤ (runs G D C r).card := by
  refine ⟨runs_live G dp C r,?_⟩
  have ok := claim_4_3 s hn dp cp rp b lower upper
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1+n^2 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (n+1+n^2)]
  exact (Nat.mul_le_mul_right _ (failure_factor hn)).trans ok

end Spanning.Color
