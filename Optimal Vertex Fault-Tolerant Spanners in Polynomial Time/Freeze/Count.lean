import Freeze.Dense
import Freeze.Middle

noncomputable section
namespace PolynomialVFT.Freeze.Stars
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {r : ℕ} {A h : ℝ}

/-- Count unordered probe cells whose exact minimum decreases by one between
consecutive bridges, excluding the initial connection. -/
def changes (r : ℕ) (A h : ℝ) : Finset (Fin (r-1) × Sym2 (V r)) :=
  (univ ×ˢ jobs r).filter fun p =>
    ∃ x y d, s(x,y) = p.2 ∧
      Exact (cost A h) (table r A h (p.1.val+1)) x y d ∧
      Exact (cost A h) (table r A h (p.1.val+2)) x y (d-1)

theorem cells (a : Scale r A h) :
    (changes r A h).card = (r-1)*r^2 := by
  have eq : changes r A h = univ ×ˢ jobs r := by
    apply filter_eq_self.mpr
    rintro ⟨i,e⟩ he
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp (mem_product.mp he).2
    obtain ⟨d,hd,h'⟩ := delta a i x y
    exact ⟨_,_,d,rfl,hd,h'⟩
  rw [eq,card_product,card_univ,Fintype.card_fin,probes]

theorem cubic (a : Scale r A h) (hr : 2 ≤ r) :
    Fintype.card (V r)^3 ≤ 250*(changes r A h).card := by
  rw [size,cells a]
  have hp := Nat.pow_le_pow_left (by omega : 4*r+2 ≤ 5*r) 3
  have hq := Nat.mul_le_mul_right (r^2) (by omega : r ≤ 2*(r-1))
  nlinarith only [hp,hq]

/-- For arbitrarily large n the squared number of changed cells exceeds
C² n^5, so explicit refreshes cannot cost O(n^(5/2)). -/
theorem exceed (C N : ℕ) :
    ∃ r : ℕ, N ≤ Fintype.card (V r) ∧ 2 ≤ r ∧ ∀ A h, Scale r A h →
      C^2*Fintype.card (V r)^5 < (changes r A h).card^2 := by
  let r := N+2+250^2*C^2
  have big : 250^2*C^2 < Fintype.card (V r) := by rw [size];unfold r;omega
  have hr : 2 ≤ r := by unfold r;omega
  refine ⟨r,by rw [size];unfold r;omega,hr,?_⟩
  intro A h a
  have hp := Nat.pow_le_pow_left (cubic a hr) 2
  have hq := Nat.mul_lt_mul_of_pos_right big (pow_pos (Nat.zero_lt_of_lt big) 5)
  apply lt_of_mul_lt_mul_left (a:=250^2)
  calc
    _ = 250^2*C^2*Fintype.card (V r)^5 := by ring
    _ < _ := hq
    _ = (Fintype.card (V r)^3)^2 := by ring
    _ ≤ _ := hp
    _ = _ := by ring
  exact Nat.zero_le _

/-- Any strictly larger fixed cutoff than 2 times the current bridge
weight admits all the repeated decreases. Take ε ≤ 1 for the 3 cutoff. -/
theorem near (r : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, Scale r A 1 ∧ ∀ i : Fin r,
      2 * wire A i < value A 1 i ∧ value A 1 i < (2+ε)*wire A i := by
  let A : ℝ := 4*r+2+(4*r+2)/ε
  have hh : 4*(r:ℝ)+2 < A := lt_add_of_pos_right _ (by positivity)
  have hA : (4*(r:ℝ)+2)/ε < A := lt_add_of_pos_left _ (by positivity)
  have hb := (div_lt_iff₀ he).mp hA
  refine ⟨A,⟨by linarith,zero_lt_one,by linarith [Nat.cast_nonneg (α:=ℝ) r]⟩,?_⟩
  intro i
  unfold value wire total
  constructor
  · linarith [lt i,Nat.cast_nonneg (α:=ℝ) i.val]
  nlinarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) r,
    mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) i.val)]

theorem far (r : ℕ) :
    ∃ A : ℝ, Scale r A A ∧ ∀ i : Fin r, 3 * wire A i < value A A i := by
  refine ⟨4*r+1,⟨by linarith,by positivity,le_rfl⟩,?_⟩
  intro i
  unfold value wire total
  linarith [lt i]

end PolynomialVFT.Freeze.Stars
