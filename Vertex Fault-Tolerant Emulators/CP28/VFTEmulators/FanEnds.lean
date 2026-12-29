import VFTEmulators.FanWeights
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def tip {D : Type} (f : Bool) (q : Coin D) := if f then q.1 else q.2.1
def patch (f : Bool) (g : Fin m × Coin (N m p)) : Coin (N m p) :=
  if f then (x g.1,g.2.2) else (g.2.1,x g.1,g.2.2.2)
theorem same {b : N m p} (i j : Fin m) : okEdge J (x i) b ↔ okEdge J (x j) b := by
  cases b <;> rfl
theorem sameR {b : N m p} (i j : Fin m) : okEdge J b (x i) ↔ okEdge J b (x j) := by
  unfold okEdge;rw [flip J b,flip J b];exact same J i j
theorem validPatch (i j : Fin m) (f : Bool) (q : Coin (N m p))
    (g : q ∈ potential J p) (e : tip f q = x i) : patch f (j,q) ∈ potential J p := by
  obtain ⟨b,c,d,_|k⟩ := q <;> cases f <;> simp [tip] at e <;>
    subst_vars <;> simp only [patch,Bool.false_eq_true,↓reduceIte,potential2,potential3] at g ⊢
  · exact ⟨g.1,(sameR J i j).mp g.2⟩
  · exact ⟨(same J i j).mp g.1,g.2⟩
  · exact ⟨g.1,g.2.1,(sameR J i j).mp g.2.2⟩
  exact ⟨(same J i j).mp g.1,g.2⟩

def fixed (p : ℕ) (i : Fin m) (f : Bool) := (potential J p).filter fun q => tip f q = x i
theorem fixedSum {s : ℕ} (hs : 0 < s) (eq : m = s^40) (cap : Cap J (s^5)) (i : Fin m) (f : Bool) :
    ∑ q ∈ fixed J p i f, slots s q ≤ 11000*s^82 := by
  let S := (univ : Finset (Fin m)) ×ˢ fixed J p i f
  have inj : Set.InjOn (patch (m := m) (p := p) f) ↑S := by
    rintro ⟨j,b,c,d,l⟩ h ⟨k,b1,c1,d1,e⟩ g eq
    have a := (mem_filter.mp (mem_product.mp h).2).2
    have z := (mem_filter.mp (mem_product.mp g).2).2
    cases f <;> simp [tip,patch] at a z eq ⊢ <;> grind
  have sub : S.image (patch f) ⊆ potential J p := by
    intro q h
    obtain ⟨⟨j,word⟩,g,rfl⟩ := mem_image.mp h
    obtain ⟨l,a⟩ := mem_filter.mp (mem_product.mp g).2
    exact validPatch J i j f word l a
  have e := (sum_le_sum_of_subset (f := slots s) sub).trans (overall J hs eq cap)
  rw [sum_image inj] at e
  have e1 : ∀ g ∈ S, slots s (patch f g) = slots s g.2 := by intro _ _;cases f <;> rfl
  rw [sum_congr rfl e1] at e
  unfold S at e
  rw [sum_product] at e;dsimp only at e;rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  apply le_of_mul_le_mul_left _ (show 0 < m by rw [eq];positivity)
  exact e.trans_eq (by rw [eq];ring)

end
end VFTEmulators.Gadget
