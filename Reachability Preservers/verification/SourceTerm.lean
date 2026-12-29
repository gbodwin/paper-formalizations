import Exponents

namespace ReachabilityPreservers.Torus
open Finset
variable {h w l r : ℕ} {C : Finset Vec}

theorem sources_ge (D : Partition h w r C) (a : Data h w l r C) :
    h*r*C.card ≤ D.centers.card := by
  let d := span w r-1
  let F := fun z : Label × ℕ => shift h w z.1 ((z.2 : ℤ)-(d : ℤ))
  have sub : paths h w C ⊆ (D.centers ×ˢ range (2*d+1)).image F := by
    intro p m
    obtain ⟨i,b,c,e⟩ := offset m (D.meets _ m)
    refine mem_image.mpr ⟨(D.owner p,(i+d).toNat),mem_product.mpr ⟨D.maps p m,?_⟩,?_⟩
    · apply mem_range.mpr
      unfold d
      omega
    · have v : ((i+d).toNat : ℤ)-(d : ℤ) = i := by unfold d;omega
      change shift h w _ (((i+d).toNat : ℤ)-(d : ℤ)) = p
      rw [v,e.symm]
  have size := (card_le_card sub).trans card_image_le
  rw [paths_card,card_product,card_range] at size
  have b : (2*d+1)*r ≤ w := by
    have x : 8*r*d < w := (span_spec a.positive.2.1 a.radius).1
    have y : 3*r < w := lt_of_lt_of_le
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 3 ≤ 3*l by have := a.layers;omega)) a.gap) a.shape
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ a.positive.2.1
  calc
    _ = h*w*C.card*r := by ring
    _ ≤ D.centers.card*(2*d+1)*r := Nat.mul_le_mul_right _ size
    _ ≤ _ := by rw [mul_assoc];gcongr

set_option exponentiation.threshold 300 in
theorem exact_parameters (t : ℕ) (large : 2 ≤ t) :
    let n := 16*t^8
    let s := 4*t^8
    let p := 4*t^10
    let h := 4*t^3
    let w := t^5
    let r := t^3
    2 ≤ n ∧ 0 < s ∧ s ≤ n ∧ 0 < p ∧ p ≤ s*n ∧ n^4*s^6 ≤ p^9 ∧
    h^2*p = n*s ∧ w^10*n^3*s^7 = p^13 ∧ r^10*n^3 = (p*s)^3 ∧
    h = 4*r ∧ h ≤ w ∧ h*w*t^2 = p ∧ s = h*t^5 ∧ 4*h*w = n := by
  have ht : 0 < t := by omega
  have b : 4 ≤ t^2 := (show 4 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left large _)
  have u : 1 ≤ t^8 := Nat.pow_pos ht
  dsimp only
  refine ⟨by omega,by positivity,by omega,by positivity,?_,?_,by ring,by ring,by ring,
    rfl,?_,by ring,by ring,by ring⟩
  · rw [show 4*t^8*(16*t^8) = 64*t^16 by ring]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))
  · rw [show (16*t^8)^4*(4*t^8)^6 = 4^14*t^80 by ring,
      show (4*t^10)^9 = 4^9*t^80*t^10 by ring]
    have x : 1024 ≤ t^10 := (show 1024 ≤ 2^10 by decide).trans (Nat.pow_le_pow_left large _)
    exact le_trans (le_of_eq (show 4^14*t^80 = 4^9*t^80*1024 by ring)) (Nat.mul_le_mul_left _ x)
  · exact (Nat.mul_le_mul_right (t^3) b).trans (le_of_eq (by ring))

/-- An unbounded failure of the intermediate source estimate for our
packing, even allowing the larger printed length of three in that estimate. -/
theorem source_obstruction {B : ℕ} (f : Rich B) (k : ℕ) :
    ∃ t : ℕ, 2 ≤ t ∧ k < t ∧
      ∃ (C : Finset Vec) (D : Partition (4*t^3) (t^5) (t^3) C),
        Data (4*t^3) (t^5) 1 (t^3) C ∧
        k*3*(4*t^3)*t^2 < (sources D).card := by
  let q := k*3*B^2+k+2
  have b := f.pos
  have v : 2 ≤ q := by unfold q;omega
  have t : q ≤ B*q := Nat.le_mul_of_pos_left _ b
  have ht : 2 ≤ B*q := v.trans t
  have hq : 0 < q := by omega
  obtain ⟨C,c,u,e⟩ := f.family q hq
  have g := (exact_parameters _ ht).2.2.2.2.2.2.2.2.2.2.1
  have a : Data (4*(B*q)^3) ((B*q)^5) 1 ((B*q)^3) C := by
    refine ⟨by decide,by positivity,?_,g,fun x m => ?_,e⟩
    · have z : 0 < (B*q)^3 := by positivity
      omega
    · have z : B*q^3 ≤ (B*q)^3 := by rw [mul_pow];exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      exact {u x m with radius := (u x m).radius.trans (by gcongr)}
  obtain ⟨D,_⟩ := lemma_four a
  refine ⟨B*q,ht,by unfold q at *;omega,C,D,a,?_⟩
  rw [source_count]
  apply lt_of_lt_of_le _ (sources_ge D a)
  rw [c]
  calc
    _ = (4*(B*q)^3)*q^2*(k*3*B^2) := by ring
    _ < (4*(B*q)^3)*q^2*(B*q)^3 := by
      have x : k*3*B^2 < (B*q)^3 :=
        lt_of_lt_of_le (by unfold q;omega : k*3*B^2 < q) (t.trans (Nat.le_self_pow (by decide) _))
      exact Nat.mul_lt_mul_of_pos_left x (by positivity)
    _ = _ := by ring

end ReachabilityPreservers.Torus
