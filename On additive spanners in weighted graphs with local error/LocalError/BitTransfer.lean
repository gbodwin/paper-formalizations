import LocalError.BitSample
namespace LocalError.Bits
open Finset Bernoulli
variable {Ω : Type} [Fintype Ω] {m q : ℕ}

theorem timeout_le (e : Ω ≃ Fin m) (hm : 0 < m) (q : ℕ) :
    2^q * (exhausted e q).card ≤ Fintype.card (Supply m q) := by
  have h := efficient hm
  rw [timeout_count,← mul_pow]
  simp only [Supply,Word,Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left (by have := capacity m; omega) _

theorem failing (e : Ω ≃ Fin m) (hm : 0 < m) (q b c : ℕ) (E : Finset Ω)
    (h : c*E.card ≤ b*Fintype.card Ω) :
    ∃ D : Finset (Supply m q),
      (2^q*c)*D.card ≤ (c+2^q*b)*Fintype.card (Supply m q) ∧
      ∀ f, f ∉ D → ∃ x, (read e q f).1 = some x ∧ x ∉ E := by
  refine ⟨exhausted e q ∪ outputs e q E,?_,?_⟩
  · have hc : c*(outputs e q E).card ≤ b*Fintype.card (Supply m q) := by
      apply Nat.le_of_mul_le_mul_left _ hm
      rw [mul_left_comm,uniform e hm,← mul_assoc]
      rw [Fintype.card_congr e,Fintype.card_fin] at h
      apply (Nat.mul_le_mul_right _ h).trans
      rw [mul_comm b m,mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_univ _))
    apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
    rw [mul_add,add_mul,mul_assoc,mul_left_comm (2^q) c,mul_assoc,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (timeout_le e hm q)) (Nat.mul_le_mul_left _ hc)
  intro f hf
  rw [mem_union,not_or] at hf
  cases hr : (read e q f).1 with
  | none => exact (hf.1 ((exhausted_mem ..).mpr hr)).elim
  | some x => exact ⟨x,rfl,fun hx => hf.2 ((outputs_mem ..).mpr ⟨x,hx,hr⟩)⟩

def labels (n t k : ℕ) := (t^n)^horizon (Fintype.card (Fin n)) t k

def stackSize (n d j : ℕ) :=
  ((labels n (Fintype.card (Fin n)) (6*d) * labels n (d*1) 6)^blocks)^j

def stackCode (n d j : ℕ) : Stack (Fin n) d j ≃ Fin (stackSize n d j) :=
  let a := tapeCode n (Fintype.card (Fin n)) (horizon (Fintype.card (Fin n)) (Fintype.card (Fin n)) (6*d))
  let b := tapeCode n (d*1) (horizon (Fintype.card (Fin n)) (d*1) 6)
  vector (vector ((Equiv.prodCongr a b).trans finProdFinEquiv) blocks) j
end LocalError.Bits
