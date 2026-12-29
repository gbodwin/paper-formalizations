import FixedStretch.Maximal
namespace FixedStretch.Transfer
open Finset
variable {X : Type} [DecidableEq X] [Fintype X]
attribute [local instance] Classical.propDecidable
def entry (b : Bool) (x y : X) := if b then (y,x) else (x,y)
def axis (b : Bool) (e : Point X) := if b then e.2 else e.1

omit [Fintype X] [DecidableEq X] in
theorem restore (b : Bool) (x : Point X) : entry b (axis b x) (axis (!b) x) = x := by
  cases b <;> rfl

def slice (P : Finset (Point X)) (b : Bool) (x : X) :=
  univ.filter fun y => entry b x y ∈ P

def clash (S : Finset (Panel X)) (B : ℕ) (b : Bool) :=
  if b then rows S B else cols S B

omit [Fintype X] in
theorem picture {P : Finset (Point X)} {u : Panel X} (h : u ∈ full P) :
    ∃ a b c d : X, u = (((a,b),(a,d)),((c,b),(c,d))) ∧
      (a,b) ∈ P ∧ (a,d) ∈ P ∧ (c,b) ∈ P ∧ (c,d) ∈ P := by
  obtain ⟨hp,hs,_⟩ := unpack h
  rcases u with ⟨⟨⟨a,b⟩,⟨e,d⟩⟩,⟨⟨c,f⟩,⟨g,i⟩⟩⟩
  simp only [Shape,roles] at hs
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hs
  exact ⟨_,_,_,_,rfl,hp⟩

theorem shared {P : Finset (Point X)} {S : Finset (Panel X)} {B : ℕ} (hs : S ⊆ full P)
    (b : Bool) (x z y : X) (hne : x ≠ z)
    (h : clash S B b (entry b x y) (entry b z y)) :
    B ≤ (slice P b x ∩ slice P b z).card := by
  cases b
  · change cols S B (x,y) (z,y) at h
    rcases h with he|he|he
    · exact False.elim (hne (Prod.mk.inj he).1)
    · let loc := fun u : Panel X => u.1.2.2
      have spec (u) (hu : u ∈ two S roles 3 2 (x,y) (z,y)) :
          let w := loc u
          u = (((x,y),(x,w)),((z,y),(z,w))) ∧ w ∈ slice P false x ∩ slice P false z := by
        obtain ⟨h₀,e₁,e₂⟩ := mem_filter.mp hu
        obtain ⟨a,d,c,v,rfl,h₁,h₂,h₃,h₄⟩ := picture (hs h₀)
        simp only [roles,Prod.mk.injEq] at e₁ e₂
        obtain ⟨rfl,rfl⟩ := e₁
        simp only [and_true] at e₂
        subst_vars
        exact ⟨rfl,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₂⟩,mem_filter.mpr ⟨mem_univ _,h₄⟩⟩⟩
      apply he.trans
      apply card_le_card_of_injOn loc (fun u hu => (spec u hu).2)
      intro u hu v hv e
      have a := (spec u hu).1
      have c := (spec v hv).1
      rw [e] at a
      exact a.trans c.symm
    · let loc := fun u : Panel X => u.1.1.2
      have spec (u) (hu : u ∈ two S roles 0 1 (x,y) (z,y)) :
          let w := loc u
          u = (((x,w),(x,y)),((z,w),(z,y))) ∧ w ∈ slice P false x ∩ slice P false z := by
        obtain ⟨h₀,e₁,e₂⟩ := mem_filter.mp hu
        obtain ⟨a,d,c,v,rfl,h₁,h₂,h₃,h₄⟩ := picture (hs h₀)
        simp only [roles,Prod.mk.injEq] at e₁ e₂
        obtain ⟨rfl,rfl⟩ := e₁
        simp only [and_true] at e₂
        subst_vars
        exact ⟨rfl,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₃⟩⟩⟩
      apply he.trans
      apply card_le_card_of_injOn loc (fun u hu => (spec u hu).2)
      intro u hu v hv e
      have a := (spec u hu).1
      have c := (spec v hv).1
      rw [e] at a
      exact a.trans c.symm
  · change rows S B (y,x) (y,z) at h
    rcases h with he|he|he
    · exact False.elim (hne (Prod.mk.inj he).2)
    · let loc := fun u : Panel X => u.2.1.1
      have spec (u) (hu : u ∈ two S roles 3 0 (y,x) (y,z)) :
          let w := loc u
          u = (((y,x),(y,z)),((w,x),(w,z))) ∧ w ∈ slice P true x ∩ slice P true z := by
        obtain ⟨h₀,e₁,e₂⟩ := mem_filter.mp hu
        obtain ⟨a,d,c,v,rfl,h₁,h₂,h₃,h₄⟩ := picture (hs h₀)
        simp only [roles,Prod.mk.injEq] at e₁ e₂
        obtain ⟨rfl,rfl⟩ := e₁
        simp only [true_and] at e₂
        subst_vars
        exact ⟨rfl,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₃⟩,mem_filter.mpr ⟨mem_univ _,h₄⟩⟩⟩
      apply he.trans
      apply card_le_card_of_injOn loc (fun u hu => (spec u hu).2)
      intro u hu v hv e
      have a := (spec u hu).1
      have c := (spec v hv).1
      rw [e] at a
      exact a.trans c.symm
    · let loc := fun u : Panel X => u.1.1.1
      have spec (u) (hu : u ∈ two S roles 2 1 (y,x) (y,z)) :
          let w := loc u
          u = (((w,x),(w,z)),((y,x),(y,z))) ∧ w ∈ slice P true x ∩ slice P true z := by
        obtain ⟨h₀,e₁,e₂⟩ := mem_filter.mp hu
        obtain ⟨a,d,c,v,rfl,h₁,h₂,h₃,h₄⟩ := picture (hs h₀)
        simp only [roles,Prod.mk.injEq] at e₁ e₂
        obtain ⟨rfl,rfl⟩ := e₁
        simp only [true_and] at e₂
        subst_vars
        exact ⟨rfl,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩⟩
      apply he.trans
      apply card_le_card_of_injOn loc (fun u hu => (spec u hu).2)
      intro u hu v hv e
      have a := (spec u hu).1
      have c := (spec v hv).1
      rw [e] at a
      exact a.trans c.symm
end FixedStretch.Transfer
