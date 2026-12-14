import OnlineReachabilityPreservers.BlockSampleChoice

/-! A single distribution of masks works for all choices of a center
and of a short list of other rows and vertices to avoid. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset BlockSample
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {h : ℕ}

noncomputable def choices (pos : 0 < h) (x : I) (B : Finset I) :=
  univ.filter fun f : I → Fin (2*h) => survives (by omega : 0 < 2*h) x B f

theorem share (pos : 0 < h) (x : I) (B : Finset I) (off : x ∉ B) (few : B.card ≤ h) :
    Fintype.card (I → Fin (2*h)) ≤ 4*h*(choices pos x B).card := by
  have pay := count_survival (by omega : 0 < 2*h) x B off
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at pay
  apply Nat.le_of_mul_le_mul_left _ pos
  let N := Fintype.card (I → Fin (2*h))
  change 2*h*N ≤ (2*h)^2 * (choices pos x B).card + B.card*N at pay
  calc
    _ ≤ (2*h)^2 * (choices pos x B).card := by
      have small := Nat.mul_le_mul_right N few
      change h*N ≤ _
      linarith only [small,pay]
    _ = _ := by ring

abbrev Trial (p n h g : ℕ) := (Fin p → Fin (2*h)) × (Fin n → Fin (2*g))

variable {p n g : ℕ}
noncomputable def cleanMasks (ph : 0 < h) (pg : 0 < g) (x : Fin p × Fin n)
    (B : Finset (Fin p)) (D : Finset (Fin n)) := choices ph x.1 B ×ˢ choices pg x.2 D

theorem joint (ph : 0 < h) (pg : 0 < g) (x : Fin p × Fin n)
    (B : Finset (Fin p)) (D : Finset (Fin n)) (i : x.1 ∉ B) (v : x.2 ∉ D)
    (small : B.card ≤ h) (few : D.card ≤ g) :
    Fintype.card (Trial p n h g) ≤ 16*h*g*(cleanMasks ph pg x B D).card := by
  rw [Fintype.card_prod,cleanMasks,card_product]
  exact (Nat.mul_le_mul (share ph _ _ i small) (share pg _ _ v few)).trans_eq (by ring)

def Active {p n h g : ℕ} (f : Trial p n h g) (x : Fin p × Fin n) : Prop :=
  (f.1 x.1).val = 0 ∧ (f.2 x.2).val = 0

theorem control {ph : 0 < h} {pg : 0 < g} {x : Fin p × Fin n}
    {B : Finset (Fin p)} {D : Finset (Fin n)} {f : Trial p n h g}
    (m : f ∈ cleanMasks ph pg x B D) :
    Active f x ∧ ∀ y, Active f y → y.1 ∉ B ∧ y.2 ∉ D := by
  obtain ⟨a,b⟩ := mem_product.mp m
  obtain ⟨hx,hi⟩ := (mem_filter.mp a).2
  obtain ⟨hy,hv⟩ := (mem_filter.mp b).2
  exact ⟨⟨congrArg Fin.val hx,congrArg Fin.val hy⟩,fun y on =>
    ⟨fun m => hi _ m (Fin.ext on.1),fun m => hv _ m (Fin.ext on.2)⟩⟩

end OnlineReachabilityPreservers.Buttress
