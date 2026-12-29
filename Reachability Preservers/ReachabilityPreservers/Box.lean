import ReachabilityPreservers.Directions

namespace ReachabilityPreservers.Directions
open Finset Parabola

def box (r q : ℕ) := Fintype.piFinset (fun _ : Fin r => range q)
theorem size (r q : ℕ) : (box r q).card = q^r := by simp [box]

def factor (r : ℕ) := 2*2^r*(r+1)

theorem construction {n p : ℕ} (r l q : ℕ) (hl : 1 ≤ l)
    (budget : factor r * (l*q)^(r+2) ≤ n) (pairs_le : (l*q^2)^(r+1) ≤ p) (cap : p ≤ n*n) :
    Lower n p n (l*(l*q^2)^(r+1)) := by
  let A := box r q ×ˢ (box r (l*q) ×ˢ range (l*q^2))
  let U := (range (l+1) ×ˢ (box r (2*(l*q)) ×ˢ range ((r+1)*(l*q^2)))).image
    (fun z => vertex z.1 z.2.1 z.2.2)
  have ac : A.card = (l*q^2)^(r+1) := by
    simp only [A,card_product,size,card_range]
    rw [pow_succ,← mul_assoc,← mul_pow]
    ring
  have un : U.card ≤ n := by
    apply card_image_le.trans
    simp only [card_product,card_range,size]
    calc
      _ ≤ (2*l)*((2*(l*q))^r*((r+1)*(l*q^2))) := Nat.mul_le_mul_right _ (by omega)
      _ = factor r * (l*q)^(r+2) := by rw [pow_add,mul_pow]; unfold factor; ring
      _ ≤ _ := budget
  have data (a) (ha : a ∈ A) (j) (hj : j ≤ l) :
      xs a j ∈ box r (2*(l*q)) ∧ ys a j < (r+1)*(l*q^2) := by
    obtain ⟨d,x⟩ := mem_product.mp ha
    obtain ⟨x,y⟩ := mem_product.mp x
    have dir (i) : a.1 i < q := mem_range.mp (Fintype.mem_piFinset.mp d i)
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      apply mem_range.mpr
      have h : a.2.1 i < l*q := mem_range.mp (Fintype.mem_piFinset.mp x i)
      have := Nat.mul_le_mul hj (dir i).le
      unfold xs
      omega
    · have b : norm a.1 ≤ r*q^2 := by
        simpa [norm] using sum_le_sum (s := univ) (fun i _ => Nat.pow_le_pow_left (dir i).le 2)
      have v := mem_range.mp y
      unfold ys
      nlinarith [Nat.mul_le_mul hj b]
  have fit : fits A (2*(l*q)) l := fun a ha j hj i =>
    (mem_range.mp (Fintype.mem_piFinset.mp (data a ha j hj).1 i)).le
  have vertex_in (a) (ha : a ∈ A) (j) (hj : j ≤ l) : pos a j ∈ U := by
    obtain ⟨x,y⟩ := data a ha j hj
    exact mem_image.mpr ⟨(j,xs a j,ys a j),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hj),mem_product.mpr ⟨x,mem_range.mpr y⟩⟩,rfl⟩
  refine pad (S := U) (G := edges A l) (P := pairs A l) un (by rfl) un le_rfl ?_ ?_
    (card_image_le.trans (ac.le.trans pairs_le)) cap ?_
  · intro z hz
    obtain ⟨⟨a,j⟩,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_product.mp ha
    have t : j+1 ≤ l := mem_range.mp v
    exact mem_product.mpr ⟨vertex_in a u j (by omega),vertex_in a u _ t⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨vertex_in a ha 0 (by omega),vertex_in a ha l le_rfl⟩
  · intro H h
    rw [← ac,mul_comm]
    exact lower fit h

end ReachabilityPreservers.Directions
