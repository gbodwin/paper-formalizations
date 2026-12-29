import FixedStretch.Tail
namespace FixedStretch.Transfer
open Finset
attribute [local instance] Classical.propDecidable
variable {X : Type} [DecidableEq X]

abbrev Point (X : Type) := X × X
abbrev Panel (X : Type) := (Point X × Point X) × Point X × Point X
def roles : Fin 4 → Panel X → Point X
  | 0 => fun y => y.1.2
  | 1 => fun y => y.2.2
  | 2 => fun y => y.2.1
  | 3 => fun y => y.1.1

noncomputable def full (P : Finset (Point X)) := boxes P Eq Eq

theorem unpack {P : Finset (Point X)} {R C : Point X → Point X → Prop} {y : Panel X}
    (h : y ∈ boxes P R C) :
    (y.1.1 ∈ P ∧ y.1.2 ∈ P ∧ y.2.1 ∈ P ∧ y.2.2 ∈ P) ∧ Shape roles y ∧
    ¬R y.1.1 y.1.2 ∧ ¬R y.2.1 y.2.2 ∧ ¬C y.1.1 y.2.1 ∧ ¬C y.1.2 y.2.2 := by
  simp only [boxes,pairs,mem_filter,mem_product,Prod.mk.injEq] at h
  obtain ⟨⟨⟨⟨a,b⟩,e₁,r₁⟩,⟨⟨c,d⟩,e₂,r₂⟩⟩,⟨e₃,e₄⟩,hc⟩ := h
  exact ⟨⟨a,b,c,d⟩,⟨e₁.symm,e₄,e₂.symm,e₃.symm⟩,r₁,r₂,not_or.mp hc⟩

theorem role_mem {P : Finset (Point X)} {y : Panel X} (h : y ∈ full P) :
    ∀ i, roles i y ∈ P := by
  obtain ⟨a,b,c,d⟩ := (unpack h).1
  intro i
  fin_cases i
  · exact b
  · exact d
  · exact c
  · exact a

omit [DecidableEq X] in
theorem recover {u v : Panel X} (hu : Shape roles u) (hv : Shape roles v)
    (h : (u.1.1 = v.1.1 ∧ u.2.2 = v.2.2) ∨ (u.1.2 = v.1.2 ∧ u.2.1 = v.2.1)) :
    u = v := by
  simp only [Shape,roles] at hu hv
  rcases u with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,i⟩⟩⟩
  rcases v with ⟨⟨⟨j,k⟩,⟨l,m⟩⟩,⟨⟨n,o⟩,⟨p,q⟩⟩⟩
  simp only [Prod.mk.injEq] at *
  grind

theorem opposite {P : Finset (Point X)} {S : Finset (Panel X)} (hs : S ⊆ full P)
    (i j : Fin 4) (hi : i.val + 2 = j.val) (x z : Point X) :
    (two S roles i j x z).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu',h₁,h₂⟩ := mem_filter.mp hu
  obtain ⟨hv',h₃,h₄⟩ := mem_filter.mp hv
  apply recover (unpack (hs hu')).2.1 (unpack (hs hv')).2.1
  have a := h₁.trans h₃.symm
  have b := h₂.trans h₄.symm
  rcases (show i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨a,b⟩
  exact Or.inl ⟨b,a⟩

theorem triple {P : Finset (Point X)} {S : Finset (Panel X)} (hs : S ⊆ full P) :
    Three S roles := by
  intro k i j hk hl hij w x z
  let T := one S roles k w ∩ two S roles i j x z
  have small (l r : Fin 4) (h : l.val+2 = r.val) (u v : Point X)
      (sub : T ⊆ two S roles l r u v) : T.card ≤ 4 :=
    (card_le_card sub).trans ((opposite hs l r h u v).trans (by decide))
  change T.card ≤ _
  have elem (y) (hy : y ∈ T) : y ∈ S ∧ roles k y = w ∧ roles i y = x ∧ roles j y = z := by
    obtain ⟨a,b⟩ := mem_inter.mp hy
    exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  rcases (show i.val+2=j.val ∨ k.val+2=i.val ∨ i.val+2=k.val ∨
      k.val+2=j.val ∨ j.val+2=k.val by omega) with h|h|h|h|h
  · exact small i j h x z inter_subset_right
  · apply small k i h w x
    intro y hy
    obtain ⟨a,b,c,_⟩ := elem _ hy
    exact mem_filter.mpr ⟨a,b,c⟩
  · apply small i k h x w
    intro y hy
    obtain ⟨a,b,c,_⟩ := elem _ hy
    exact mem_filter.mpr ⟨a,c,b⟩
  · apply small k j h w z
    intro y hy
    obtain ⟨a,b,_,d⟩ := elem _ hy
    exact mem_filter.mpr ⟨a,b,d⟩
  · apply small j k h z w
    intro y hy
    obtain ⟨a,b,_,d⟩ := elem _ hy
    exact mem_filter.mpr ⟨a,d,b⟩

def bounds (S : Finset (Panel X)) (D B : ℕ) :=
  (∀ i x, (one S roles i x).card ≤ D) ∧
  ∀ (i j : Fin 4), i.val+1=j.val ∨ (i=0 ∧ j=3) → ∀ x z, (two S roles i j x z).card ≤ B

theorem initial {P : Finset (Point X)} {S : Finset (Panel X)} {D B : ℕ} (hs : S ⊆ full P)
    (hb : 1 ≤ B) (h : bounds S D B) (l : ℕ) : Reg S roles 0 D B l := by
  refine ⟨fun i _ => h.1 i,?_⟩
  intro i j hij _ x z
  rw [ite_eq_right (Nat.not_lt_zero _)]
  by_cases he : i.val + 2 = j.val
  · exact (opposite hs i j he x z).trans hb
  exact h.2 i j (by omega) x z
end FixedStretch.Transfer
