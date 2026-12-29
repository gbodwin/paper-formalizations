import PolynomialVFT.Storage
noncomputable section
namespace PolynomialVFT
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
namespace Separate
variable {V : Type} [Fintype V]

/-- A uniform set of distinct functions with short per-function descriptions.
The shared vertex numbering and dimensions do not depend on the key. -/
theorem efficient51 (rank : V ≃ Fin (Fintype.card V)) (δ : ℝ) (hd : 1 < δ)
    (q : ℕ) [NeZero q] :
    let B := precision δ
    let L := depth V
    let W := width q B L
    ∃ (J : Type) (_ : Fintype J) (h : J → V → ZMod q),
      0 < Fintype.card J ∧ Fintype.card J ≤ 2^54*B^7*q^4*L^2 ∧
      Function.Injective h ∧
      (∀ x y, x ≠ y → (count (fun i => h i x = h i y) : ℝ)/Fintype.card J ≤ δ/q) ∧
      (∀ i y, count (fun x => h i x = y) ≤ Fintype.card V/q+1) ∧
      (q ≤ Fintype.card V → Balanced h q) ∧
      (∀ i, ∃ c : Code, c.fields.length ≤ W+11 ∧ (∀ a ∈ c.fields, a < 2^W) ∧
        ∀ x, ((c.run L (stages L) q (rank x).val).1 : ZMod q) = h i x ∧
          (c.run L (stages L) q (rank x).val).2 ≤ 10*L+27) := by
  obtain ⟨J,fj,h,hp,hs,hi,hc,hl,hb,he⟩ := distinct51 rank δ hd q
  refine ⟨J,fj,h,hp,hs,hi,hc,hl,hb,fun i => ?_⟩
  obtain ⟨c,hk,hv⟩ := he i
  have hu := storage (NeZero.pos q) (precision_bounds hd).1 (by unfold depth; omega) hk
  exact ⟨c,hu.1,hu.2,hv⟩

variable [DecidableEq V]

theorem distinct_deterministic (G : SimpleGraph V) (rank : V ≃ Fin (Fintype.card V))
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) :
    let _ : NeZero (8*f) := ⟨by omega⟩
    let M := 2^54 * (8*f)^4 * (depth V)^2
    (¬Dense G f ∧ Result G G w k f 1) ∨
    (Dense G f ∧ ∃ (J : Type) (_ : Fintype J) (h : J → V → ZMod (8*f)),
      Function.Injective h ∧ (∀ j, Quick rank 1 M (h j)) ∧ package G w k f 2 M h) := by
  intro
  by_cases hd : Dense G f
  · obtain ⟨J,fj,h,hp,hs,hi,hc,hl,_,he⟩ := distinct51 rank 2 (by norm_num) (8*f)
    have : Nonempty J := Fintype.card_pos_iff.mp hp
    have hprec : precision 2 = 1 := by norm_num [precision]
    rw [hprec,one_pow,mul_one] at hs
    unfold limit at he
    rw [hprec,one_pow,mul_one] at he
    refine .inr ⟨hd,J,fj,h,hi,he,package_of hd hk hf hs ?_⟩
    apply assembled G w hw k f 2 hk hf hd.1
    · intro j y
      apply le_trans (Nat.mul_le_mul_left _ (hl j y))
      simpa [Groups] using group_bound (q := 8*f) hd.1 (by omega)
    · exact at_two hf _ hc
    · rw [ZMod.card]
  · exact .inl ⟨hd,sparse_case G w hw hk hd⟩
end Separate
end PolynomialVFT
