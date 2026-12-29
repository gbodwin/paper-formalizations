import Directed.EmitMask
namespace Directed.Emit
open Poly Maker Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) {n e : ℕ} (ix : V ≃ Fin n)
    (g : V → ℚ) (f : Finset V → ℚ)

def lookup (w : Word (n+1)) : ℚ :=
  let S := payload ix w
  (∑ j, if w = label ix false {j} then g j else 0) +
    if w = label ix true S ∧ validMask G U a b S = true then f S else 0

theorem row_sum (w : Word (n+1)) :
    let R := rowSet G U a b
    lookup G U a b ix g f w =
      ∑ i : V ⊕ ↥R, if w = labels ix R i then Sum.elim g (fun S => f S.val) i else 0 := by
  intro R
  rw [Fintype.sum_sum_type]
  unfold lookup
  dsimp only [labels,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr]
  congr 1
  let S := payload ix w
  have unique (T : ↥R) (h : w = label ix true T.val) : S = T.val :=
    (congrArg (payload ix) h).trans (payload_label ix true T.val)
  split
  · next h =>
      let T : ↥R := ⟨S,(mask_iff G U a b S).mp h.2⟩
      rw [sum_eq_single_of_mem T (mem_univ _)]
      · symm; apply ite_eq_left; exact h.1
      intro Y _ ne
      exact ite_eq_right fun p => (ne (Subtype.ext (unique Y p).symm)).elim
  next h =>
    symm
    apply sum_eq_zero
    intro T _
    apply ite_eq_right
    intro p
    exfalso
    apply h
    change w = label ix true S ∧ validMask G U a b S = true
    rw [unique T p]
    exact ⟨p,(mask_iff G U a b _).mpr T.property⟩

def contract (s : Fin n → Record n e) :=
  ∑ k, lookup G U a b ix g f (s k).1 * readQ (s k).2

theorem contract_eq (s : Fin n → Record n e) :
    let R := rowSet G U a b
    contract G U a b ix g f s =
      dot (Sum.elim g (fun S => f S.val)) (readY (labels ix R) s) := by
  intro R
  simp only [contract,row_sum,dot,readY,mul_sum,sum_mul,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [sum_comm]

theorem dual_nn {I : Type} (l : I ↪ Word (n+1)) (s : Fin n → Record n e) (i : I) :
    0 ≤ readY l s i := by
  apply sum_nonneg
  intro k _
  split
  · unfold readQ
    positivity
  exact le_rfl
end Directed.Emit
