import Directed.EmitCost
namespace Directed.Emit
open Poly Maker Height Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) {n e k : ℕ} (ix : V ≃ Fin n) (p : Packet V n e)

def columnBits (n e k : ℕ) := n*(n*(k+1)+k+1+(e+2)+1)

theorem lookup_small {g : V → ℚ} {f : Finset V → ℚ}
    (h : ∀ i, Small k (g i)) (t : ∀ S, Small k (f S)) (w : Word (n+1)) :
    Small (n*(k+1)+k+1) (lookup G U a b ix g f w) := by
  have c := Fintype.card_congr ix
  rw [Fintype.card_fin] at c
  unfold lookup
  dsimp only
  apply Small.add
  · conv => lhs; rw [← c,← card_univ]
    apply small_sum
    intro i _
    split
    · exact h _
    exact zero _
  split
  · exact t _
  exact zero _

theorem contract_small {g : V → ℚ} {f : Finset V → ℚ}
    (h : ∀ i, Small k (g i)) (t : ∀ S, Small k (f S)) :
    Small (columnBits n e k) (contract G U a b ix g f p.2) := by
  unfold contract columnBits
  exact (small_sum univ _ (fun i _ =>
    (lookup_small G U a b ix h t (p.2 i).1).mul (fraction_small (p.2 i).2))).mono
      (by rw [card_univ,Fintype.card_fin])

theorem audit_digits {B : ℚ} (h : Small k (4*B)) :
    (∀ j, Small (columnBits n e k) (column G U a b ix p j)) ∧
    Small (columnBits n e k) (bill G U a b ix B p) ∧
    Small (n*(e+3)) (dot (fun _ => -1) (readX p)) := by
  refine ⟨fun j => ?_,contract_small G U a b ix p (fun _ => h) (fun _ => (one _).neg),?_⟩
  · apply contract_small
    · intro i
      split
      · exact one _
      exact zero _
    intro S
    split
    · exact (one _).neg
    exact zero _
  have c := Fintype.card_congr ix
  rw [Fintype.card_fin] at c
  simp only [dot,neg_mul,one_mul,readX]
  exact (small_sum univ _ (fun i _ => (fraction_small (p.1 i)).neg)).mono (by rw [card_univ,c])

theorem cross {x y : ℚ} (h : Small k x) (t : Small e y) :
    x.num.natAbs*y.den ≤ 2^(k+e) ∧ y.num.natAbs*x.den ≤ 2^(k+e) := by
  rw [pow_add,mul_comm y.num.natAbs]
  exact ⟨Nat.mul_le_mul h.1 t.2,Nat.mul_le_mul h.2 t.1⟩
end Directed.Emit
