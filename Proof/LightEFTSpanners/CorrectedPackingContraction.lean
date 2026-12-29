import LightEFTSpanners.CorrectedPackingFlow

/-! Contract every component of a common block at once. The vertex
type remains fixed. Edge identities outside the block remain available,
even when the contraction makes them into loops. -/
namespace LightEFTSpanners.Pack
open Finset HalfSupport
variable {U E : Type*} [DecidableEq U] {G : Net U E} {D B T : Finset E}
  {k r : ℕ} {a b c : U}

theorem robust_iff : Robust G D r a b ↔
    ∀ S, (boundary G D S).card < r → (a ∈ S ↔ b ∈ S) := by
  constructor
  · intro h S hs
    have hn : ¬ Cross S a b := fun hc => not_lt_of_ge (h S hc) hs
    unfold Cross at hn
    tauto
  · intro h S hs
    by_contra! hn
    have hh := h S hn
    unfold Cross at hs
    tauto

theorem Robust.refl (G : Net U E) (D : Finset E) (r : ℕ) (a : U) : Robust G D r a a :=
  robust_iff.mpr fun _ _ => Iff.rfl

theorem Robust.symm (h : Robust G D r a b) : Robust G D r b a :=
  robust_iff.mpr fun S hs => (robust_iff.mp h S hs).symm

theorem Robust.trans (h : Robust G D r a b) (g : Robust G D r b c) :
    Robust G D r a c :=
  robust_iff.mpr fun S hs => (robust_iff.mp h S hs).trans (robust_iff.mp g S hs)

theorem Robust.imp (h : Robust G D r a b) (g : ∀ e ∈ D, Spans G T e) :
    Robust G T 1 a b ∨ r = 0 := by
  by_cases hr : r = 0
  · exact Or.inr hr
  left
  intro S hs
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero hr) (h S hs))
  obtain ⟨f,hf,hc⟩ := g e (mem_filter.mp he).1 S (mem_filter.mp he).2
  exact card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hc⟩⟩

def remap (G : Net U E) (ρ : U → U) : Net U E := fun e => (ρ (G e).1,ρ (G e).2)

variable [DecidableEq E] [Fintype U] {ρ : U → U}

def pulled (ρ : U → U) (S : Finset U) := univ.filter fun v => ρ v ∈ S

@[simp] theorem mem_pulled (ρ : U → U) (S : Finset U) (a : U) :
    a ∈ pulled ρ S ↔ ρ a ∈ S := by simp [pulled]

theorem boundary_remap (hρ : ∀ e ∈ B, ρ (G e).1 = ρ (G e).2) (D : Finset E) (S : Finset U) :
    boundary (remap G ρ) (D \ B) S = boundary G D (pulled ρ S) := by
  ext e
  unfold boundary
  rw [mem_filter,mem_filter,mem_sdiff]
  simp only [Across,remap,Cross,mem_pulled]
  by_cases he : e ∈ B
  · simp [he,hρ e he]
  · simp [he]

theorem robust_remap (hρ : ∀ e ∈ B, ρ (G e).1 = ρ (G e).2)
    (h : Robust G D r a b) : Robust (remap G ρ) (D \ B) r (ρ a) (ρ b) := by
  intro S hs
  rw [boundary_remap hρ]
  exact h _ (by simpa only [Cross,mem_pulled] using hs)

omit [Fintype U] in
theorem robust_lift (hr : ∀ v, Robust G B 1 v (ρ v))
    (hc : ∀ e ∈ B, Spans G D e)
    (h : Robust (remap G ρ) T 1 (ρ a) (ρ b)) :
    Robust G (D ∪ T) 1 a b := by
  apply robust_iff.mpr
  intro S hs
  have hf : ∀ e ∈ D ∪ T, ¬ Across G e S := by
    intro e he hn
    exact not_lt_of_ge (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hn⟩⟩) hs
  have hb : (boundary G B S).card < 1 := by
    by_contra! hn
    obtain ⟨e,he⟩ := card_pos.mp hn
    obtain ⟨f,hf',hfc⟩ := hc e (mem_filter.mp he).1 S (mem_filter.mp he).2
    exact hf f (mem_union_left _ hf') hfc
  have side (v : U) := robust_iff.mp (hr v) S hb
  have ht : (boundary (remap G ρ) T S).card < 1 := by
    by_contra! hn
    obtain ⟨e,he⟩ := card_pos.mp hn
    obtain ⟨he',hcr⟩ := mem_filter.mp he
    exact hf e (mem_union_right _ he') (by simpa only [Across,Cross,remap,← side] using hcr)
  exact (side a).trans ((robust_iff.mp h S ht).trans (side b).symm)

end LightEFTSpanners.Pack
