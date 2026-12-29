import Directed.OnlineBound

namespace Directed.Poly
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

def dot (a x : J → ℚ) := ∑ j, a j * x j
def shift (x z : J → ℚ) (t : ℚ) (j : J) := x j + t*z j

theorem dot_shift (a x z : J → ℚ) (t : ℚ) :
    dot a (shift x z t) = dot a x + t*dot a z := by
  simp only [dot,shift,mul_add,mul_left_comm t,sum_add_distrib,mul_sum]

def feasible (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ) :=
  ∀ i, dot (A i) x ≤ b i
def tight (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ) :=
  univ.filter fun i => dot (A i) x = b i
def optimal (A : I → J → ℚ) (b : I → ℚ) (d x : J → ℚ) :=
  feasible A b x ∧ ∀ y, feasible A b y → dot d y ≤ dot d x
def fixedOn (A : I → J → ℚ) (b : I → ℚ) (x z : J → ℚ) :=
  ∀ i, dot (A i) x = b i → dot (A i) z = 0

variable {A : I → J → ℚ} {b : I → ℚ} {d x z : J → ℚ}

theorem ray (f : feasible A b x) (g : fixedOn A b x z) :
    ∃ t : ℚ, 0 < t ∧ feasible A b (shift x z t) ∧
      tight A b x ⊆ tight A b (shift x z t) ∧
      ((∃ i, 0 < dot (A i) z) → tight A b x ⊂ tight A b (shift x z t)) := by
  let S := univ.filter fun i => 0 < dot (A i) z
  let r (i : I) := (b i - dot (A i) x) / dot (A i) z
  have go (t : ℚ) (ht : 0 < t) (h : ∀ i ∈ S, t ≤ r i) :
      feasible A b (shift x z t) ∧ tight A b x ⊆ tight A b (shift x z t) := by
    constructor
    · intro i
      rw [dot_shift]
      by_cases e : 0 < dot (A i) z
      · have := (le_div_iff₀ e).mp (h i (mem_filter.mpr ⟨mem_univ _,e⟩))
        linarith
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt e))).trans (f i)
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,by rw [dot_shift,g i v,mul_zero,add_zero,v]⟩
  by_cases e : ∃ i, 0 < dot (A i) z
  · obtain ⟨i,hi⟩ := e
    obtain ⟨j,hj,hmin⟩ := S.exists_min_image r ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have pos := (mem_filter.mp hj).2
    have ne : dot (A j) x ≠ b j := fun t => pos.ne' (g j t)
    have ht : 0 < r j := div_pos (sub_pos.mpr (lt_of_le_of_ne (f j) ne)) pos
    have a := go (r j) ht hmin
    refine ⟨_,ht,a.1,a.2,fun _ => ⟨a.2,fun rev => ne (mem_filter.mp (rev ?_)).2⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,by rw [dot_shift]; unfold r; rw [div_mul_cancel₀ _ pos.ne']; ring⟩
  have a := go 1 one_pos (fun i hi => (e ⟨i,(mem_filter.mp hi).2⟩).elim)
  exact ⟨_,one_pos,a.1,a.2,fun v => (e v).elim⟩

theorem flat (f : optimal A b d x) (g : fixedOn A b x z) : dot d z = 0 := by
  have aux (u : J → ℚ) (h : fixedOn A b x u) : dot d u ≤ 0 := by
    obtain ⟨t,pos,v,_⟩ := ray f.1 h
    have e := f.2 _ v
    rw [dot_shift] at e
    exact le_of_mul_le_mul_left (by rw [mul_zero]; linarith) pos
  apply le_antisymm (aux z g)
  have e (a : J → ℚ) : dot a (fun j => -z j) = -dot a z := by simp [dot,sum_neg_distrib]
  have h := aux (fun j => -z j) (fun i hi => by rw [e,g _ hi,neg_zero])
  rw [e] at h
  exact neg_nonpos.mp h
end Directed.Poly
