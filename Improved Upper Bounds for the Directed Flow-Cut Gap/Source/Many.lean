import Source.Deletion
noncomputable section
namespace Directed.Source
open Finset Witness
open scoped Classical
variable {I J V : Type} {m : ℕ} {A B : Cells I m} {k : ℕ}
    {b : Fin m → V} {d : J → V → ℝ} {tag : I → J}
    {S : Finset (Link m)} {τ : ℝ}

def distinct (tag : I → J) (A : Cells I m) :=
  ∀ x ∈ A, ∀ y ∈ A, tag x.1 = tag y.1 → x.2 = y.2 → x = y

theorem assign (h : Deletes (allowed b d tag S τ) A B k) :
    ∃ f : I × Fin m → Link m, ∀ x ∈ A \ B, allowed b d tag S τ x (f x) := by
  have e (x : I × Fin m) : ∃ a, x ∈ A \ B → allowed b d tag S τ x a := by
    by_cases z : x ∈ A \ B
    · obtain ⟨a,t⟩ := (transcript h).2.2.2 x z
      exact ⟨a,fun _ => t⟩
    exact ⟨(x.2,x.2),fun t => False.elim (z t)⟩
  choose f r using e
  exact ⟨f,r⟩

variable [Fintype J]
def value (d : J → V → ℝ) (x y : V) := ∑ j, gain (d j) x y

theorem lemma21 (u : distinct tag A) (f : I × Fin m → Link m)
    (pay : ∀ x ∈ A \ B, allowed b d tag S τ x (f x)) (e : Link m) :
    (∑ x ∈ A \ B with f x = e, credit b d (tag x.1) (f x)) ≤ 2*value d (b e.1) (b e.2) := by
  let T := (A \ B).filter (fun x => f x = e)
  let g (x : I × Fin m) := (tag x.1,x.2)
  let c (x : J × Fin m) := credit b d x.1 e
  have inj : Set.InjOn g ↑T := by
    intro x hx y hy he
    exact u x (mem_sdiff.mp (mem_filter.mp hx).1).1 y (mem_sdiff.mp (mem_filter.mp hy).1).1
      (congrArg Prod.fst he) (congrArg (fun x : J × Fin m => x.2) he)
  have sub : T.image g ⊆ univ ×ˢ ({e.1,e.2} : Finset (Fin m)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,r⟩ := mem_filter.mp hx
    have a := (pay x hx).2.1
    rw [r] at a
    simpa [g] using a
  calc
    _ = ∑ x ∈ T.image g, c x := by
        rw [sum_image inj]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
    _ ≤ ∑ x ∈ univ ×ˢ ({e.1,e.2} : Finset (Fin m)), c x :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left ..)
    _ ≤ _ := by
      rw [sum_product,value,mul_sum]
      apply sum_le_sum
      intro i _
      simp only [c,credit,sum_const,nsmul_eq_mul]
      have a : ({e.1,e.2} : Finset (Fin m)).card ≤ 2 :=
        (card_insert_le ..).trans (by simp)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast a) (le_max_left ..)

theorem lemma22 (u : distinct tag A) (h : Deletes (allowed b d tag S τ) A B k)
    (hk : 0 < k) :
    ∃ e ∈ S, (k:ℝ)*τ ≤ 2*S.card*value d (b e.1) (b e.2) := by
  obtain ⟨f,p⟩ := assign h
  have k' := (transcript h).2.2.1
  obtain ⟨x,hx⟩ := card_pos.mp (hk.trans_eq k'.symm : 0 < (A \ B).card)
  obtain ⟨e,he,r⟩ := exists_max_image S (fun e => value d (b e.1) (b e.2)) ⟨_,(p x hx).1⟩
  refine ⟨e,he,?_⟩
  calc
    _ = ∑ _ ∈ A \ B, τ := by rw [sum_const,nsmul_eq_mul,k']
    _ ≤ ∑ x ∈ A \ B, credit b d (tag x.1) (f x) :=
      sum_le_sum (fun i hi => (p i hi).2.2)
    _ = ∑ a ∈ S, ∑ x ∈ A \ B with f x = a, credit b d (tag x.1) (f x) :=
      (sum_fiberwise_of_maps_to (fun i hi => (p i hi).1) _).symm
    _ ≤ ∑ _ ∈ S, 2*value d (b e.1) (b e.2) :=
      sum_le_sum (fun a ha => (lemma21 u f p a).trans
        (mul_le_mul_of_nonneg_left (r a ha) (by norm_num)))
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
end Directed.Source
