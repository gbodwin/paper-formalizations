import FixedStretch.Protocol
namespace FixedStretch.Transfer
open Finset
attribute [local instance] Classical.propDecidable
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

noncomputable def pairs (P : Finset Y) (a : Y → X) (R : Y → Y → Prop) :=
  (P ×ˢ P).filter fun p => a p.1 = a p.2 ∧ ¬ R p.1 p.2

theorem first_moment (P : Finset Y) (a : Y → X) (R : Y → Y → Prop)
    (S : Finset X) (ha : ∀ y ∈ P, a y ∈ S) (g : ℕ)
    (hr : ∀ y ∈ P, (P.filter fun z => a z = a y ∧ R y z).card ≤ g) :
    P.card^2 ≤ S.card * ((pairs P a R).card + P.card*g) := by
  let d := fun x => (P.filter fun z => a z = x).card
  have hcs : P.card^2 ≤ S.card * ∑ x ∈ S, d x^2 := by
    have eq : ∑ x ∈ S, d x = P.card := distribution a S P ha
    simpa [eq] using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) d
  have hf : ∑ x ∈ S, d x^2 = ∑ y ∈ P, d (a y) := by
    rw [← sum_fiberwise_of_maps_to ha]
    apply sum_congr rfl
    intro x _
    have eq : ∑ y ∈ P with a y = x, d (a y) =
        ∑ _y ∈ P with a _y = x, d x :=
      sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    rw [eq,sum_const,smul_eq_mul,sq]
  rw [hf] at hcs
  have hp : ∀ p ∈ pairs P a R, p.1 ∈ P := fun p h =>
    (mem_product.mp (mem_filter.mp h).1).1
  refine hcs.trans (Nat.mul_le_mul_left _ ?_)
  rw [← distribution Prod.fst P (pairs P a R) hp,← smul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  let J := P.filter fun z => a z = a y
  have h₁ : (J.filter (R y)).card ≤ g := by
    simpa [J,filter_filter] using hr y hy
  have h₂ : (J.filter (fun z => ¬ R y z)).card ≤
      ((pairs P a R).filter fun p => p.1 = y).card := by
    apply card_le_card_of_injOn (fun z => (y,z))
    · intro z hz
      obtain ⟨hz',hn⟩ := mem_filter.mp hz
      obtain ⟨hp',he⟩ := mem_filter.mp hz'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hp'⟩,he.symm,hn⟩,rfl⟩
    exact fun _ _ _ _ h => (Prod.mk.inj h).2
  change J.card ≤ _
  rw [← card_filter_add_card_filter_not (s := J) (R y),add_comm]
  exact Nat.add_le_add h₂ h₁

noncomputable def boxes (P : Finset (X × Y)) (R C : (X × Y) → (X × Y) → Prop) :=
  pairs (pairs P Prod.fst R) (fun z => (z.1.2,z.2.2))
    (fun u v => C u.1 v.1 ∨ C u.2 v.2)

theorem second_moment (P : Finset (X × Y)) (R C : (X × Y) → (X × Y) → Prop)
    (B : Finset Y) (hb : ∀ y ∈ P, y.2 ∈ B) (g : ℕ)
    (hc : ∀ y ∈ P, (P.filter fun z => z.2 = y.2 ∧ C y z).card ≤ g) :
    (pairs P Prod.fst R).card^2 ≤ B.card^2 *
      ((boxes P R C).card + (pairs P Prod.fst R).card*(2*g)) := by
  let W := pairs P Prod.fst R
  let col := fun u : (X × Y) × (X × Y) => (u.1.2,u.2.2)
  have mem (u) (hu : u ∈ W) : u.1 ∈ P ∧ u.2 ∈ P ∧ u.1.1 = u.2.1 := by
    obtain ⟨hp,he,_⟩ := mem_filter.mp hu
    exact ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,he⟩
  have hs : ∀ u ∈ W, col u ∈ B ×ˢ B := fun u hu =>
    mem_product.mpr ⟨hb _ (mem u hu).1,hb _ (mem u hu).2.1⟩
  rw [sq B.card,← card_product]
  apply first_moment W col _ _ hs
  intro u hu
  let A := W.filter fun v => col v = col u ∧ C u.1 v.1
  let D := W.filter fun v => col v = col u ∧ C u.2 v.2
  have hA : A.card ≤ g := by
    refine le_trans ?_ (hc _ (mem u hu).1)
    apply card_le_card_of_injOn Prod.fst
    · intro v hv
      obtain ⟨hv',he,hc'⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem v hv').1,(Prod.mk.inj he).1,hc'⟩
    intro v hv z hz eq
    obtain ⟨hv',he,_⟩ := mem_filter.mp hv
    obtain ⟨hz',he',_⟩ := mem_filter.mp hz
    exact Prod.ext eq (Prod.ext ((mem v hv').2.2.symm.trans
      ((congrArg Prod.fst eq).trans (mem z hz').2.2)) (Prod.mk.inj (he.trans he'.symm)).2)
  have hD : D.card ≤ g := by
    refine le_trans ?_ (hc _ (mem u hu).2.1)
    apply card_le_card_of_injOn Prod.snd
    · intro v hv
      obtain ⟨hv',he,hc'⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem v hv').2.1,(Prod.mk.inj he).2,hc'⟩
    intro v hv z hz eq
    obtain ⟨hv',he,_⟩ := mem_filter.mp hv
    obtain ⟨hz',he',_⟩ := mem_filter.mp hz
    exact Prod.ext (Prod.ext ((mem v hv').2.2.trans
      ((congrArg Prod.fst eq).trans (mem z hz').2.2.symm)) (Prod.mk.inj (he.trans he'.symm)).1) eq
  rw [two_mul]
  refine le_trans (card_le_card ?_) ((card_union_le A D).trans (Nat.add_le_add hA hD))
  intro v hv
  obtain ⟨hv',he,hc'|hc'⟩ := (by simpa only [mem_filter] using hv : v ∈ W ∧ col v = col u ∧ (C u.1 v.1 ∨ C u.2 v.2))
  · exact mem_union_left _ (mem_filter.mpr ⟨hv',he,hc'⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hv',he,hc'⟩)

theorem moments {m r n W Q g : ℕ} (h₁ : m^2 ≤ r*(W+m*g))
    (h₂ : W^2 ≤ n^2*(Q+W*(2*g))) (hr : 2*r*g ≤ m) (hn : 8*r*n^2*g ≤ m^2) :
    m^4 ≤ 8*r^2*n^2*Q := by
  by_cases h : r = 0
  · simp [h] at h₁
    simp [h₁]
  have hw : m^2 ≤ 2*r*W := by nlinarith only [h₁,Nat.mul_le_mul_right m hr]
  have ht : 4*n^2*g ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*r by omega)
    exact le_trans (le_of_eq (by ring : 2*r*(4*n^2*g) = 8*r*n^2*g)) (hn.trans hw)
  have hq : W^2 ≤ 2*n^2*Q := by nlinarith only [h₂,Nat.mul_le_mul_right W ht]
  calc
    _ = (m^2)^2 := by ring
    _ ≤ (2*r*W)^2 := Nat.pow_le_pow_left hw _
    _ = (2*r)^2*W^2 := by ring
    _ ≤ (2*r)^2*(2*n^2*Q) := Nat.mul_le_mul_left _ hq
    _ = _ := by ring

theorem supersaturation (A : Finset X) (B : Finset Y) (P : Finset (X × Y))
    (hp : P ⊆ A ×ˢ B) (R C : (X × Y) → (X × Y) → Prop) (g : ℕ)
    (hr : ∀ y ∈ P, (P.filter fun z => z.1 = y.1 ∧ R y z).card ≤ g)
    (hc : ∀ y ∈ P, (P.filter fun z => z.2 = y.2 ∧ C y z).card ≤ g)
    (h₁ : 2*A.card*g ≤ P.card) (h₂ : 8*A.card*B.card^2*g ≤ P.card^2) :
    P.card^4 ≤ 8*A.card^2*B.card^2*(boxes P R C).card :=
  moments (first_moment P Prod.fst R A (fun _ hy => (mem_product.mp (hp hy)).1) g hr)
    (second_moment P R C B (fun _ hy => (mem_product.mp (hp hy)).2) g hc) h₁ h₂
end FixedStretch.Transfer
