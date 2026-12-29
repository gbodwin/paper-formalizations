import Directed.Eliminate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

namespace Directed.LP
open Finset
variable {I J K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype I] [Fintype J]

def Primal (A : I → J → K) (b : I → K) (x : J → K) :=
  (∀ j, 0 ≤ x j) ∧ (∀ i, ∑ j, A i j * x j ≤ b i)

def Dual (A : I → J → K) (d : J → K) (y : I → K) :=
  (∀ i, 0 ≤ y i) ∧ (∀ j, d j ≤ ∑ i, A i j * y i)

variable {A : I → J → K} {b : I → K} {d : J → K} {x : J → K} {y : I → K}

theorem weak (hx : Primal A b x) (hy : Dual A d y) :
    ∑ j, d j * x j ≤ ∑ i, b i * y i := by
  calc
    _ ≤ ∑ j, (∑ i, A i j * y i) * x j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)
    _ = ∑ i, (∑ j, A i j * x j) * y i := by
      simp only [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx.2 i) (hy.1 i)

private abbrev Cert (I J K : Type) := (I → K) × (J → K) × K
private def pos (p : Cert I J K) : Prop :=
  (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2.1 j) ∧ 0 ≤ p.2.2
private def rhs (b : I → K) (d : J → K) (p : Cert I J K) :=
  (∑ i, b i * p.1 i) - ∑ j, d j * p.2.1 j
private def coeff (A : I → J → K) (b : I → K) (d : J → K) (p : Cert I J K) :
    I ⊕ J → K
  | .inl i => p.2.2 * b i - ∑ j, A i j * p.2.1 j
  | .inr j => (∑ i, A i j * p.1 i) - p.2.2 * d j

private theorem good (hx : Primal A b x) (hy : Dual A d y)
    (p : Cert I J K) (hp : pos p) (h : ∀ j ∈ univ, 0 ≤ coeff A b d p j) : 0 ≤ rhs b d p := by
  apply sub_nonneg.mpr
  have hf : Primal A (fun i => p.2.2 * b i) p.2.1 :=
    ⟨hp.2.1, fun i => sub_nonneg.mp (h (.inl i) (mem_univ _))⟩
  have hg : Dual A (fun j => p.2.2 * d j) p.1 :=
    ⟨hp.1, fun j => sub_nonneg.mp (h (.inr j) (mem_univ _))⟩
  rcases hp.2.2.eq_or_lt with he | he
  · simp only [← he, zero_mul] at hf hg
    exact le_trans (weak hf hy) (by simpa using weak hx hg)
  · have hm := weak hf hg
    simp only [mul_assoc, ← mul_sum] at hm
    exact le_of_mul_le_mul_left hm he

private theorem mix (A : I → J → K) (b : I → K) (d : J → K)
    (p q : Cert I J K) (hp : pos p) (hq : pos q) (u v : K) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ r, pos r ∧ rhs b d r = u * rhs b d p + v * rhs b d q ∧
      ∀ j, coeff A b d r j = u * coeff A b d p j + v * coeff A b d q j := by
  refine ⟨(fun i => u*p.1 i+v*q.1 i, fun j => u*p.2.1 j+v*q.2.1 j, u*p.2.2+v*q.2.2),
    ⟨fun i => add_nonneg (mul_nonneg hu (hp.1 i)) (mul_nonneg hv (hq.1 i)),
     fun j => add_nonneg (mul_nonneg hu (hp.2.1 j)) (mul_nonneg hv (hq.2.1 j)),
     add_nonneg (mul_nonneg hu hp.2.2) (mul_nonneg hv hq.2.2)⟩, ?_, ?_⟩
  · simp only [rhs, mul_add, sum_add_distrib, mul_sub, mul_sum, mul_left_comm u, mul_left_comm v]
    ring
  · intro j
    cases j <;>
      simp only [coeff, mul_add, sum_add_distrib, mul_sub, mul_sum, mul_left_comm u, mul_left_comm v] <;>
      ring

/-- Finite strong LP duality with attainment, including empty index types. -/
theorem strong (hx : Primal A b x) (hy : Dual A d y) :
    ∃ f g, Primal A b f ∧ Dual A d g ∧ ∑ j, d j * f j = ∑ i, b i * g i := by
  classical
  let p : I → Cert I J K := fun i => (fun k => if i = k then 1 else 0, fun _ => 0, 0)
  let q : J → Cert I J K := fun j => (fun _ => 0, fun k => if j = k then 1 else 0, 0)
  let z : Cert I J K := (fun _ => 0, fun _ => 0, 1)
  let T := insert z ((univ.image p) ∪ (univ.image q))
  have ht : ∀ r ∈ T, pos r := by
    intro r hr
    rcases mem_insert.mp hr with rfl | h
    · simp [pos, z]
    rcases mem_union.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      simp [pos, p]
      intro k; split <;> simp
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      simp [pos, q]
      intro k; split <;> simp
  obtain ⟨s,hs,hT⟩ := eliminate _ _ _ pos (mix A b d) (good hx hy) T ht
  let f : J → K := fun j => s (.inr j)
  let g : I → K := fun i => s (.inl i)
  have hf : Primal A b f := by
    refine ⟨fun j => hs _, fun i => ?_⟩
    have h := hT (p i) (by simp [T])
    rw [Fintype.sum_sum_type] at h
    simpa [coeff,rhs,p,f,mul_ite] using h
  have hg : Dual A d g := by
    refine ⟨fun i => hs _, fun j => ?_⟩
    have h := hT (q j) (by simp [T])
    rw [Fintype.sum_sum_type] at h
    simpa [coeff,rhs,q,g,mul_ite,sum_neg_distrib] using h
  refine ⟨f,g,hf,hg,le_antisymm (weak hf hg) ?_⟩
  have h := hT z (mem_insert_self _ _)
  rw [Fintype.sum_sum_type] at h
  simpa [coeff,rhs,z,f,g,sum_neg_distrib,← sub_eq_add_neg] using h
end Directed.LP
