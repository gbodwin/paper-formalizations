import Tail22
noncomputable section
open scoped Classical
open Finset Real
namespace Wrap
variable {I U V : Type} [Fintype I] [Fintype U] [Fintype V] {u : U → ℝ} {v : V → ℝ}

def read (F : U × V → ℝ) (D : Region U V) :=
  ∑ x, ∑ y, if D (x,y) then F (x,y) else 0
def eval (F X : U × V → ℝ) := ∑ x, ∑ y, F (x,y)*X (x,y)

theorem expand (F : U × V → ℝ) (A : I → Box U V) :
    eval F (value A) = ∑ i, (A i).c * read F (A i).hit := by
  simp only [eval,value,read,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  by_cases h : (A i).hit (x,y) <;> simp [Box.atP,h,mul_comm]

abbrev Label (I : Type) := (I → Prop) × (I → Prop)
def block (A : I → Box U V) (l : Label I) (p : U × V) :=
  ((fun i => (A i).row p.1) = l.1) ∧ ((fun i => (A i).col p.2) = l.2)
def entry (A : I → Box U V) (l : Label I) :=
  ∑ i, if l.1 i ∧ l.2 i then (A i).c else 0

omit [Fintype U] [Fintype V] in
theorem partition (A : I → Box U V) (p : U × V) (g : Label I → ℝ) :
    ∑ l, (if block A l p then g l else 0) =
      g ((fun i => (A i).row p.1),(fun i => (A i).col p.2)) := by
  let L : Label I := ((fun i => (A i).row p.1),(fun i => (A i).col p.2))
  have hh (l : Label I) : block A l p ↔ L = l := by simp [block,L,Prod.ext_iff]
  simp_rw [hh]
  simp [L]

theorem grouped (F : U × V → ℝ) (A : I → Box U V) (g : ℝ → ℝ) :
    eval F (fun p => g (value A p)) = ∑ l, g (entry A l) * read F (block A l) := by
  simp only [eval,read,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [mul_ite,mul_zero]
  rw [partition A (x,y) (fun l => g (entry A l) * F (x,y))]
  rw [mul_comm]
  simp only [value,entry,Box.atP,Box.hit]
  congr 2
  apply sum_congr rfl
  intro i _
  by_cases h : (A i).row x ∧ (A i).col y <;> simp [h]

def Test (u : U → ℝ) (v : V → ℝ) (F : U × V → ℝ) (z : ℝ) :=
  ∀ (P : U → Prop) (Q : V → Prop),
    |read F (fun p => P p.1 ∧ Q p.2)| ≤ z*√(area u v (fun p => P p.1 ∧ Q p.2))

theorem dual (hu : Prob u) (hv : Prob v) {F : U × V → ℝ} {z : ℝ} (hz : 0 < z)
    (ht : Test u v F z) (A : I → Box U V) (he : energy u v (value A) ≤ 1) :
    |eval F (value A)| ≤ 2^Fintype.card I * z := by
  let g (l : Label I) := |entry A l| * √(area u v (block A l))
  have hg : ∑ l, g l ^ 2 = energy u v (value A) := by
    have hh : energy u v (value A) =
        eval (fun p => u p.1*v p.2) (fun p => (value A p)^2) := by
      simp only [energy,eval,mul_sum,mul_assoc]
    rw [hh,grouped _ A (fun z => z^2)]
    apply sum_congr rfl
    intro l _
    unfold g
    rw [mul_pow,sq_abs,sq_sqrt (area_nn hu hv _)]
    rfl
  have hh : (∑ l, g l) ≤ 2^Fintype.card I := by
    have he' := sum_mul_sq_le_sq_mul_sq univ g (fun _ => (1:ℝ))
    simp only [mul_one,hg,one_pow,sum_const,card_univ,nsmul_eq_mul] at he'
    have hcard : Fintype.card (Label I) = (2^Fintype.card I)^2 := by
      simp [Label,pow_two]
    rw [hcard] at he'
    push_cast at he'
    apply le_of_sq_le_sq _ (by positivity)
    exact he'.trans (by simpa using mul_le_mul_of_nonneg_right he (sq_nonneg ((2:ℝ)^Fintype.card I)))
  have eq := grouped F A id
  simp only [id_eq] at eq
  rw [eq]
  calc
    _ ≤ ∑ l, |entry A l * read F (block A l)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, g l*z := by
      apply sum_le_sum
      intro l _
      unfold g
      rw [abs_mul,mul_assoc,mul_comm (√_)]
      exact mul_le_mul_of_nonneg_left (ht (fun x => (fun i => (A i).row x) = l.1)
        (fun y => (fun i => (A i).col y) = l.2)) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hh hz.le
end Wrap
