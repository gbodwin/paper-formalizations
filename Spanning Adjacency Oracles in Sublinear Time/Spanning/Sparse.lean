import Spanning.MultiScale

namespace Spanning.Scan
open Finset Color Multi
variable {n r : ℕ} {G : Graph (Vertex n)}

def volume (G : Graph (Vertex n)) := ∑ v, deg G v

theorem edges_le (G : Graph (Vertex n)) : G.card ≤ volume G := by
  let set := fun v => (nb G v).image (fun u => (v,u))
  have sub : G ⊆ univ.biUnion set := by
    intro e h
    exact mem_biUnion.mpr ⟨e.1,mem_univ _,mem_image.mpr
      ⟨e.2,mem_filter.mpr ⟨mem_univ _,Or.inl h⟩,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

theorem min_volume (G : Graph (Vertex n)) (hn : 2 ≤ n) :
    n * minDegree G hn ≤ volume G := by
  simpa [volume] using sum_le_sum (s := univ) fun v _ => min_lower G hn v

/-- The test for average degree below √n uses no rounded division. -/
def early (G : Graph (Vertex n)) : Prop := (volume G)^2 < n^3

theorem return_all (hn : 2 ≤ n) (h : early G) (r : ℕ) :
    Spanner G G 3 ∧ r * delta G hn (base .three n) * G.card ≤ 4*r*n^2 := by
  constructor
  · apply spanner_of_edges Subset.rfl
    exact fun _ h => (Short.edge h).relax (by decide)
  let b := base .three n
  obtain ⟨bp,lo,hi⟩ := base_spec .three hn
  change (b-1)^2 < n at lo
  change n ≤ b^2 at hi
  change 0 < b at bp
  have a : volume G < n*b := by
    have c : (volume G)^2 < (n*b)^2 := by
      apply lt_of_lt_of_le h
      rw [mul_pow,show n^3 = n^2*n by ring]
      exact Nat.mul_le_mul_left _ hi
    exact lt_of_not_ge fun le => c.not_ge (Nat.pow_le_pow_left le _)
  have v := min_volume G hn
  have q : minDegree G hn ≤ b :=
    (Nat.lt_of_mul_lt_mul_left (v.trans_lt a)).le
  have small : b^2 ≤ 4*n := by
    by_cases z : b = 1
    · rw [z]; omega
    have t : b ≤ 2*(b-1) := by omega
    have := Nat.pow_le_pow_left t 2
    linarith
  change r * max b (minDegree G hn) * G.card ≤ _
  rw [max_eq_left q]
  apply le_trans (Nat.mul_le_mul_left _ ((edges_le G).trans a.le))
  have := Nat.mul_le_mul_left (r*n) small
  linarith

end Spanning.Scan
