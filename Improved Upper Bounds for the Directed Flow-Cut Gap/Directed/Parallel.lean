import Directed.Weighted
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace Directed
open Finset
variable {V U : Type}

theorem Can.map [DecidableEq U] {G : V → V → Prop} {H : U → U → Prop}
    {S : Finset V} {a b : V} (h : Can G S a b) (f : V → U)
    (he : ∀ x y, G x y → H (f x) (f y)) : Can H (S.image f) (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | edge e => exact .edge (he _ _ e)
  | step e hx _ ih => exact .step (he _ _ e) (mem_image_of_mem f hx) ih

abbrev Copies (m : V → ℕ) := Σ v, Fin (m v)
def parallel (G : V → V → Prop) (m : V → ℕ) (x y : Copies m) := G x.1 y.1

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {G : V → V → Prop} {m : V → ℕ} {w : V → K}

theorem far_parallel [DecidableEq V] (hw : ∀ x, 0 ≤ w x) {a b : Copies m}
    (hf : Far G w a.1 b.1) :
    Far (parallel G m) (fun x => w x.1) a b := by
  intro S hs
  exact (hf _ (hs.map Sigma.fst (fun _ _ e => e))).trans
    (sum_image_le_of_nonneg (fun x _ => hw x))

/-- Project only completely cut fibres. All uncut internal fibres can be routed simultaneously. -/
theorem pull_parallel [DecidableEq V] [Fintype V] (hm : ∀ x, 0 < m x) (hw : ∀ x, 0 ≤ w x)
    {Y : Finset (Copies m)} (hy : Cuts (parallel G m) (fun x => w x.1) Y) :
    ∃ X : Finset V, Cuts G w X ∧ ∑ x ∈ X, m x ≤ Y.card := by
  classical
  let X := univ.filter (fun x => ∀ i : Fin (m x), (⟨x, i⟩ : Copies m) ∈ Y)
  refine ⟨X, ?_, ?_⟩
  · intro a b hf S hs
    by_contra! h
    have free : ∀ x, ∃ i : Fin (m x), x ∈ S → (⟨x, i⟩ : Copies m) ∉ Y := by
      intro x
      by_cases hx : x ∈ S
      · have e := h x hx
        simp only [X, mem_filter, mem_univ, true_and, not_forall] at e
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

theorem copies_size [Fintype V] (m : V → ℕ) :
    Fintype.card (Copies m) = ∑ x, m x := by
  simp [Copies, Fintype.card_sigma]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem copies_total [Fintype V] (m : V → ℕ) (w : V → K) :
    ∑ x : Copies m, w x.1 = ∑ x, (m x : K) * w x := by
  rw [Fintype.sum_sigma]
  simp [nsmul_eq_mul]

end Directed
