import UnequalPorts
set_option autoImplicit false
open Modular21 Periodic61
open scoped Classical
noncomputable section
namespace Unequal
variable {l t γ : ℕ} {S T V : Type} (F J : Alphabet l)

def trim (a : Finset (Label F)) : Alphabet l where
  modulus := F.modulus
  letter i := ∃ x ∈ a, x.val.val=i
  positive i h := by obtain ⟨x,_,rfl⟩ := h;exact F.positive _ x.property
  bound i h := by obtain ⟨x,_,rfl⟩ := h;exact F.bound _ x.property
  free i h u g v w := by
    obtain ⟨x,_,rfl⟩ := h
    refine F.free _ x.property u g ?_ w
    intro b e
    obtain ⟨y,_,rfl⟩ := v b e
    exact y.property

def identify (a : Finset (Label F)) : ↥a ≃ Label (trim F a) :=
  Equiv.ofBijective (fun x => ⟨x.val.val, x.val, x.property, rfl⟩) (by
    constructor
    · intro x y e
      exact Subtype.ext (Subtype.ext (congrArg (fun z : Label (trim F a) => z.val) e))
    intro y
    obtain ⟨z,g,h⟩ := y.property
    exact ⟨⟨z,g⟩,Subtype.ext (Fin.ext h)⟩)

theorem choose (X : Finset V) (h : X.card ≤ Fintype.card (Label F)) :
    ∃ A : Alphabet l, A.modulus=F.modulus ∧ (∀ i, A.letter i → F.letter i) ∧
      Nonempty (Label A ≃ ↥X) := by
  obtain ⟨f⟩ : Nonempty (↥X ↪ Label F) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  let a := Finset.univ.map f
  have e : a.card=X.card := by simp [a]
  refine ⟨trim F a,rfl,?_,⟨Fintype.equivOfCardEq ?_⟩⟩
  · rintro i ⟨x,_,rfl⟩;exact x.property
  rw [← Fintype.card_congr (identify F a),Fintype.card_coe,Fintype.card_coe,e]

/-- Finite imbalanced second level. The two cardinal inequalities
allow trimming an existing alphabet without changing its modulus.
The ambient graph is unweighted, including the subdivision vertices. -/
theorem fit [Fintype V] {X Y : Finset V} (hl : 2 ≤ l) (hg : 0<γ) (d : Disjoint X Y)
    (u : X.card ≤ Fintype.card (Label F)) (v : Y.card ≤ Fintype.card (Label J))
    (E : V → V → Prop) (A : Finset (↥X × ↥Y))
    (routes : ∀ z ∈ A, Way (fun i j => E i j ∨ E j i) z.1.val z.2.val γ) :
    ∃ (L R : Alphabet l) (p : Label L ≃ ↥X) (s : Label R ≃ ↥Y),
      L.modulus=F.modulus ∧ R.modulus=J.modulus ∧
      (∀ i, L.letter i → F.letter i) ∧ (∀ i, R.letter i → J.letter i) ∧
      Fintype.card (Expanded L R (γ*(2*l-1)) V) =
        2*(F.modulus*J.modulus) + ((2*l-1)*(F.modulus*J.modulus*Fintype.card V) +
          l*(F.modulus*J.modulus*(X.card+Y.card))*(γ*(2*l-1)-1)) ∧
      Fintype.card (Demand L R p s A) = F.modulus*J.modulus*A.card ∧
      Function.Injective (endpoints L R p s A) ∧ ∀ q : Demand L R p s A,
        Way (edge L R (connect L R d p s) E (γ*(2*l-1)))
          (.inl (false,(endpoints L R p s A q).1)) (.inl (true,(endpoints L R p s A q).2))
          (γ*(2*l+1)*(2*l-1)) := by
  obtain ⟨L,g,o,⟨p⟩⟩ := choose F X u
  obtain ⟨R,h,k,⟨s⟩⟩ := choose J Y v
  refine ⟨L,R,p,s,g,h,o,k,?_,?_,distinct L R p s A hl,paths L R d p s A E hl hg routes⟩
  · rw [count,Fintype.card_congr p,Fintype.card_congr s,Fintype.card_coe,Fintype.card_coe,g,h]
  rw [number,g,h]
end Unequal
end
