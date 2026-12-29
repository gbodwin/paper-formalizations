import Weighted.Series
namespace Directed.Weighted
open Finset
variable {V K : Type} [Fintype V] [LinearOrder V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {s : K} {n N A : ℕ} (G : V → V → Prop) [DecidableRel G] {c w : V → K}

def decode (m : V → ℕ) (Y : Finset (Copies m)) :=
  univ.filter (fun x => ∀ i : Fin (m x), (⟨x, i⟩ : Copies m) ∈ Y)

omit [FloorSemiring K] [DecidableRel G] in
theorem decode_spec {m : V → ℕ} (hm : ∀ x, 0 < m x) (hw : ∀ x, 0 ≤ w x)
    {Y : Finset (Copies m)} (hy : Cuts (parallel G m) (fun x => w x.1) Y) :
    Cuts G w (decode m Y) ∧ ∑ x ∈ decode m Y, m x ≤ Y.card := by
  let X := decode m Y
  refine ⟨?_, ?_⟩
  · change Cuts G w X
    intro a b hf S hs
    by_contra! h
    have free : ∀ x, ∃ i : Fin (m x), x ∈ S → (⟨x, i⟩ : Copies m) ∉ Y := by
      intro x
      by_cases hx : x ∈ S
      · have e := h x hx
        simp only [X, decode, mem_filter, mem_univ, true_and, not_forall] at e
        obtain ⟨i, hi⟩ := e
        exact ⟨i, fun _ => hi⟩
      exact ⟨⟨0, hm x⟩, fun he => (hx he).elim⟩
    choose i hi using free
    let f : V → Copies m := fun x => ⟨x, i x⟩
    have ht : Can (parallel G m) (S.image f) (f a) (f b) := hs.map f (fun _ _ e => e)
    obtain ⟨y, hy', hmem⟩ := hy (f a) (f b) (far_parallel hw hf) _ ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy'
    exact hi x hx hmem
  · have sub : X.sigma (fun x => (univ : Finset (Fin (m x)))) ⊆ Y := by
      intro y hy'
      exact (mem_filter.mp (mem_sigma.mp hy').1).2 y.2
    simpa only [card_sigma, card_univ, Fintype.card_fin] using card_le_card sub


@[instance_reducible]
def dupDec (L : Finset V) (m : V → ℕ) : DecidableRel (parallel (close G L) m) :=
  fun x y => decideClose G L x.1 y.1

def dup (c w : V → K) (C : ℕ) : Plan (Finset V) :=
  let L := univ.filter (fun x => 2 * bill c w < c x)
  let m := copies c (bill c w) (∑ x, w x)
  letI := copyOrder m
  letI := dupDec G L m
  (unit (parallel (close G L) m) (fun x => boosted w L x.1) C).map (fun Y => decode m Y \ L)
end Directed.Weighted
