import VFTEmulators.RejectProbability
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

open Gadget
def shortWords (X : Finset V) (z v : V) : Finset (Coin V) :=
  X.image (fun x => (x,v,z,none)) ∪ X.image (fun x => (v,x,z,none))
def longWords (X Y : Finset V) (z v : V) : Finset (Coin V) :=
  (X ×ˢ Y).image (fun p => (p.1,p.2,z,some v)) ∪
  (X ×ˢ Y).image (fun p => (p.2,p.1,v,some z))

theorem exactWords (X Y : Finset V) (z v : V) (i : Coin V) :
    i ∈ shortWords X z v ∪ longWords X Y z v ↔
    (∃ x ∈ X, word i = [x,z,v] ∨ word i = [v,z,x]) ∨
    (∃ x ∈ X, ∃ y ∈ Y, word i = [x,z,v,y] ∨ word i = [y,v,z,x]) := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · left
      rcases mem_union.mp h with h|h <;> obtain ⟨x,m,rfl⟩ := mem_image.mp h
      · exact ⟨x,m,Or.inl rfl⟩
      exact ⟨x,m,Or.inr rfl⟩
    right
    rcases mem_union.mp h with h|h <;> obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp h <;>
      obtain ⟨a,b⟩ := mem_product.mp m
    · exact ⟨x,a,y,b,Or.inl rfl⟩
    exact ⟨x,a,y,b,Or.inr rfl⟩
  rintro (⟨x,a,h|h⟩|⟨x,a,y,b,h|h⟩)
  · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,a,wordInj h.symm⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,a,wordInj h.symm⟩))
  · exact mem_union_right _ (mem_union_left _
      (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,b⟩,wordInj h.symm⟩))
  exact mem_union_right _ (mem_union_right _
    (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,b⟩,wordInj h.symm⟩))

theorem shortSize {X : Finset V} (sep : v ∉ X) (z : V) :
    (shortWords X z v).card = 2*X.card := by
  have dis : Disjoint (X.image (fun x => (x,v,z,(none : Option V))))
      (X.image (fun x => (v,x,z,(none : Option V)))) := by
    rw [disjoint_left]
    intro q a b
    obtain ⟨x,h,rfl⟩ := mem_image.mp a
    obtain ⟨y,_,e⟩ := mem_image.mp b
    have eq : v = x := congrArg Prod.fst e
    exact sep (eq.symm ▸ h)
  unfold shortWords
  rw [card_union_of_disjoint dis,card_image_of_injective,card_image_of_injective,two_mul]
  · intro a b h;simpa using h
  · intro a b h;simpa using h

theorem longSize (X Y : Finset V) (sep : z ≠ v) :
    (longWords X Y z v).card = 2*(X.card*Y.card) := by
  unfold longWords
  rw [card_union_of_disjoint,card_image_of_injective,card_image_of_injective,card_product,two_mul]
  · rintro ⟨a,b⟩ ⟨c,e⟩ eq; simp at eq; exact Prod.ext eq.2 eq.1
  · rintro ⟨a,b⟩ ⟨c,e⟩ eq; simpa using eq
  · rw [disjoint_left]
    intro q a b
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    obtain ⟨y,_,e⟩ := mem_image.mp b
    exact sep (congrArg (fun p => p.2.2.1) e.symm)

variable [Fintype V] (hd : 0 < d) (r : Sym2 V → ℕ)
theorem probability {X Y : Finset V} (two : 2 ≤ d) (sep : v ∉ X) (ne : z ≠ v)
    (cx : X.card = d) (cy : Y.card = d)
    (risk : Finset (Length.Tape V d 3)) (small : 8192*risk.card ≤ Fintype.card (Length.Tape V d 3))
    (P : Length.Tape V d 3 → Prop)
    (safe : ∀ t ∉ risk, (∀ i ∈ shortWords X z v ∪ longWords X Y z v, ¬actual hd r t i) → P t) :
    Fintype.card (Length.Tape V d 3) ≤ 8192 * cutCount P := by
  have a : ∀ i ∈ shortWords X z v, depth i = 1 := by
    intro i h
    rcases mem_union.mp h with l|l <;> obtain ⟨_,_,rfl⟩ := mem_image.mp l <;> rfl
  have b : ∀ i ∈ longWords X Y z v, depth i = 2 := by
    intro i h
    rcases mem_union.mp h with l|l <;> obtain ⟨_,_,rfl⟩ := mem_image.mp l <;> rfl
  have dis : Disjoint (shortWords X z v) (longWords X Y z v) := by
    apply disjoint_left.mpr
    intro i m h
    exact (by decide : (1 : Fin 3) ≠ 2) ((a i m).symm.trans (b i h))
  apply lower hd r _ _ two dis _ _ a b risk small P safe
  · rw [shortSize sep,cx]
  rw [longSize X Y ne,cx,cy,pow_two]

end
end VFTEmulators.Reject
