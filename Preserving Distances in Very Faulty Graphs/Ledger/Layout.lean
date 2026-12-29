import Ledger.Transfer
namespace VeryFaulty.Unit.Identify
open Finset Sum
variable {W I J A B : Type} {X : I → W} {Y : J → W}
  {u : I → A} {v : J → B}

theorem side (hu : Function.Injective u) (hx : Function.Injective X)
    (tag : A ↪ B) :
    ∃ f : A ↪ W ⊕ B, (∀ i, f (u i) = inl (X i)) ∧
      ∀ a, (∃ i, u i = a) ∨ f a = inr (tag a) := by
  classical
  let f := fun a => if h : ∃ i, u i = a then (inl (X h.choose) : W ⊕ B) else inr (tag a)
  have hit (i) : f (u i) = inl (X i) := by
    have h : ∃ j, u j = u i := ⟨i,rfl⟩
    simp only [f,dite_eq_left h,hu h.choose_spec]
  have miss (a) (h : ¬∃ i, u i = a) : f a = inr (tag a) := by simp [f,h]
  have inj : Function.Injective f := by
    intro a b h
    by_cases ha : ∃ i, u i = a
    · obtain ⟨i,rfl⟩ := ha
      rw [hit] at h
      by_cases hb : ∃ j, u j = b
      · obtain ⟨j,rfl⟩ := hb
        rw [hit] at h
        exact congrArg u (hx (inl.inj h))
      · rw [miss _ hb] at h; contradiction
    · rw [miss _ ha] at h
      by_cases hb : ∃ j, u j = b
      · obtain ⟨j,rfl⟩ := hb
        rw [hit] at h; contradiction
      · rw [miss _ hb] at h
        exact tag.injective (inr.inj h)
  exact ⟨⟨f,inj⟩,hit,fun a => or_iff_not_imp_left.mpr (miss a)⟩

abbrev Space (W A B : Type) := W ⊕ (A ⊕ B)

theorem layout [DecidableEq W] [DecidableEq A] [DecidableEq B]
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (apart : ∀ i j, X i ≠ Y j) (K : Edges W) :
    ∃ D : Layout (fun i => (inl (X i) : Space W A B)) (fun j => inl (Y j)) u v,
      On (lift inl K) D.Z := by
  obtain ⟨f,hf,lf⟩ := side hu hx (⟨inl,inl_injective⟩ : A ↪ A ⊕ B)
  obtain ⟨q,hq,lq⟩ := side hv hy (⟨inr,inr_injective⟩ : B ↪ A ⊕ B)
  let Z := fun a : Space W A B => ∃ z, a = inl z
  refine ⟨⟨Z,f,q,?_,hf,hq,fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_,?_⟩,?_⟩
  · intro a b h
    rcases lf a with ⟨i,rfl⟩|e <;> rcases lq b with ⟨j,rfl⟩|g
    · rw [hf,hq] at h; exact apart i j (inl.inj h)
    · rw [hf,g] at h; contradiction
    · rw [e,hq] at h; contradiction
    · rw [e,g] at h; exact Sum.inl_ne_inr (inr.inj h)
  · rintro a ⟨z,h⟩
    exact (lf a).resolve_right (fun e => by rw [e] at h; contradiction)
  · rintro b ⟨z,h⟩
    exact (lq b).resolve_right (fun e => by rw [e] at h; contradiction)
  · intro x y h
    obtain ⟨⟨a,b⟩,_,eq⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩

theorem embed [DecidableEq W] (B : Type) [DecidableEq B] {K : Edges W} {L g k : ℕ}
    (h : Inner K X Y L g k) :
    Inner (lift (inl : W → W ⊕ B) K) (fun i => inl (X i)) (fun j => inl (Y j)) L g k := by
  let f := (inl : W → W ⊕ B)
  have pull {U : Edges (W ⊕ B)} (sub : U ⊆ lift f K) {x y : W} {a : ℕ}
      (p : Walk U one (f x) (f y) a) : Walk (restrict f U K) one x y a := by
    apply walk_map p (Sum.elim id (fun _ => x))
    intro s t he
    obtain ⟨⟨b,c⟩,hbc,eq⟩ := mem_image.mp (sub he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact mem_filter.mpr ⟨hbc,he⟩
  refine ⟨?_,?_,?_⟩
  · intro x y he hr
    obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨e,he,eq⟩ := mem_image.mp hr
    exact h.1 hab ((map_inj (show Function.Injective f from inl_injective)
      (show mapEdge f e = mapEdge f (b,a) from eq)) ▸ he)
  · intro i j a p
    exact h.2.1 i j a ((pull (Subset.refl _) p).mono (filter_subset _ _))
  intro U sub hc
  obtain ⟨i,j,p,far⟩ := h.2.2 (restrict f U K) (filter_subset _ _)
    (lt_of_le_of_lt (restrict_card inl_injective) hc)
  exact ⟨i,j,walk_map p f (fun _ _ e => lift_mem _ e),fun _ q => far _ (pull sub q)⟩
end VeryFaulty.Unit.Identify
