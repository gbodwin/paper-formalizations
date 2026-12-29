import ShortcutComm.Unspanned

/-! The bit vectors in Theorem 25 are indexed by the public edges.
The packet uses the public enumeration of the set computed locally.
Its length is fixed even when the shortcut protocol fails. -/

namespace ShortcutComm

abbrev VectorBits (I : Type) := I → Bool

def Disj {I : Type} (x y : VectorBits I) : Prop := ∀ i, x i = false ∨ y i = false

namespace Paths
noncomputable section
variable {V : Type} [DecidableEq V] {P : Family V} {D : ℕ}

abbrev Index (P : Family V) := ↥(edges P)
abbrev Bits (P : Family V) := VectorBits (Index P)

def privateGraph (P : Family V) (x : Bits P) : Graph V :=
  fun u v => ∃ h : (u,v) ∈ edges P, x ⟨(u,v),h⟩ = false

def joint (P : Family V) (x y : Bits P) := privateGraph P x ⊔ privateGraph P y

theorem subgraph (P : Family V) (x y : Bits P) : joint P x y ≤ graph P := by
  rintro a b (⟨h,_⟩ | ⟨h,_⟩) <;> exact h

theorem present (P : Family V) (x y : Bits P) (e : Index P) :
    joint P x y e.val.1 e.val.2 ↔ x e = false ∨ y e = false := by
  constructor
  · rintro (⟨_,h⟩ | ⟨_,h⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl ⟨e.property,h⟩
    · exact .inr ⟨e.property,h⟩

theorem disj_iff (P : Family V) (x y : Bits P) :
    Disj x y ↔ graph P ≤ joint P x y :=
  ⟨fun h a b he => (present P x y ⟨(a,b),he⟩).mpr (h _),
    fun h e => (present P x y e).mp (h _ _ e.property)⟩

def budget (P : Family V) (D : ℕ) := P.card * D

def asIndex (P : Family V) (H : Graph V) (e : ↥(pending P H)) : Index P :=
  ⟨e.val,pending_sub P H e.property⟩

def order (P : Family V) (H : Graph V) := Fintype.equivFin ↥(pending P H)

def pack (P : Family V) (D : ℕ) (H : Graph V) (x : Bits P) : VectorBits (Fin (budget P D)) :=
  fun i => if hi : i.val < Fintype.card ↥(pending P H) then
    x (asIndex P H ((order P H).symm ⟨i.val,hi⟩)) else false

theorem packed (P : Family V) (D : ℕ) (H : Graph V) (x y : Bits P) (hf : Fits P H D) :
    Disj (pack P D H x) (pack P D H y) ↔ rel (pending P H) ≤ joint P x y := by
  constructor
  · intro h a b hm
    let e : ↥(pending P H) := ⟨(a,b),hm⟩
    let i := order P H e
    have hi := i.isLt
    have hb : i.val < budget P D := by
      apply Nat.lt_of_lt_of_le hi
      rw [Fintype.card_coe]; exact hf.card
    have he := h ⟨i.val,hb⟩
    simp only [pack,hi,↓reduceDIte,Fin.eta,i,Equiv.symm_apply_apply] at he
    exact (present P x y (asIndex P H e)).mpr he
  · intro h i
    unfold pack
    split
    · rename_i hi
      let e := (order P H).symm ⟨i.val,hi⟩
      exact (present P x y (asIndex P H e)).mp (h _ _ e.property)
    · exact .inl rfl

def Test (P : Family V) (D : ℕ) (H : Graph V) (y : Bits P)
    (m : VectorBits (Fin (budget P D))) := Fits P H D ∧ Disj m (pack P D H y)

open Classical in
def bob (P : Family V) (D : ℕ) (H : Graph V) (y : Bits P)
    (m : VectorBits (Fin (budget P D))) : Bool := decide (Test P D H y m)

theorem bob_spec (h : System P) (x y : Bits P) {H : Graph V} (hv : Valid (joint P x y) H D) :
    bob P D H y (pack P D H x) = true ↔ Disj x y := by
  classical
  rw [bob,decide_eq_true_eq,disj_iff,h.test (subgraph P x y) hv]
  exact ⟨fun ha => ⟨ha.1,(packed P D H x y ha.1).mp ha.2⟩,
    fun ha => ⟨ha.1,(packed P D H x y ha.1).mpr ha.2⟩⟩

end
end Paths
end ShortcutComm
