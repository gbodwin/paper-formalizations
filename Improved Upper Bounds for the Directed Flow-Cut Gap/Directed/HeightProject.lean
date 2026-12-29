import Directed.HeightInterval

namespace Directed.Height
open Finset
open scoped Classical
abbrev Row (J : Type) := (J → ℚ) × ℚ
variable {J : Type} {T : Finset (Row J)} {S : Finset J} {j : J}
    {x : J → ℚ} {b : ℕ}

def Bounded (T : Finset (Row J)) (b : ℕ) :=
  ∀ p ∈ T, (∀ k, Small b (p.1 k)) ∧ Small b p.2

def Fits (S : Finset J) (T : Finset (Row J)) (x : J → ℚ) :=
  (∀ k, 0 ≤ x k) ∧ ∀ p ∈ T, ∑ k ∈ S, p.1 k * x k ≤ p.2

def cancel (j : J) (e : Row J × Row J) : Row J :=
  let p := e.1
  let q := e.2
  (fun k => -q.1 j * p.1 k + p.1 j * q.1 k, -q.1 j * p.2 + p.1 j * q.2)

noncomputable def pairs (j : J) (T : Finset (Row J)) :=
  (T ×ˢ T).filter fun e => 0 < e.1.1 j ∧ e.2.1 j < 0

noncomputable def project (j : J) (T : Finset (Row J)) :=
  (T.filter fun p => 0 ≤ p.1 j) ∪ (pairs j T).image (cancel j)

theorem shrink (h : Bounded T b) (j : J) : Bounded (project j T) (4*b+1) := by
  intro r hr
  rcases mem_union.mp hr with hr | hr
  · obtain ⟨a,d⟩ := h r (mem_filter.mp hr).1
    exact ⟨fun k => (a k).mono (by omega),d.mono (by omega)⟩
  obtain ⟨⟨p,q⟩,he,rfl⟩ := mem_image.mp hr
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp he).1
  obtain ⟨a,d⟩ := h p hp
  obtain ⟨a',d'⟩ := h q hq
  rw [show 4*b+1=b+b+(b+b)+1 by omega]
  exact ⟨fun k => ((a' j).neg.mul (a k)).add ((a j).mul (a' k)),
    ((a' j).neg.mul d).add ((a j).mul d')⟩

theorem restrict (hj : j ∉ S) (f : Fits (insert j S) T x) : Fits S (project j T) x := by
  refine ⟨f.1,?_⟩
  intro r hr
  rcases mem_union.mp hr with hr | hr
  · obtain ⟨hr,hj'⟩ := mem_filter.mp hr
    have h := f.2 r hr
    rw [sum_insert hj] at h
    exact (le_add_of_nonneg_left (mul_nonneg hj' (f.1 j))).trans h
  obtain ⟨⟨p,q⟩,he,rfl⟩ := mem_image.mp hr
  obtain ⟨hm,hpos,hneg⟩ := mem_filter.mp he
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  have u := f.2 p hp
  have v := f.2 q hq
  rw [sum_insert hj] at u v
  dsimp only at hpos hneg
  simp only [cancel,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left u (neg_nonneg.mpr hneg.le),
    mul_le_mul_of_nonneg_left v hpos.le]

end Directed.Height
