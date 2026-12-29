import PathDiscrepancy.Coins
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! The full finite uniform distribution for the random choices of §5.
Each seed is counted once, even when different seeds produce the same output. -/
namespace PathDiscrepancy
open Finset
universe u
variable {X : Type u} [DecidableEq X] {I : Type*}

abbrev Seed (F : Finset X) := ↥F → Bool

def extendSeed (F : Finset X) (b : Seed F) (x : X) : Bool :=
  if h : x ∈ F then b ⟨x,h⟩ else false

theorem seed_count (F : Finset X) : (univ : Finset (Seed F)).card = 2^F.card := by
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

/-- The external fair-sign specialization of Proposition 3.11 with its
sample space fixed. Values outside the finite support are never queried. -/
def UniformTail : Prop :=
  ∀ {X : Type u} [DecidableEq X] (F : Finset X), ∀ T ⊆ F,
    ∀ a : X → ℤ, (∀ x ∈ T, |a x| ≤ 1) → ∀ r : ℕ,
      2^r * (univ.filter (fun b : Seed F =>
        2*T.card*r < (signedSum T a (extendSeed F b)).natAbs^2)).card ≤ 2 * 2^F.card

def failures (F : Finset X) (P : Finset I) (answer : Seed F → I → ℤ) (D : ℕ) :=
  P.biUnion fun i => univ.filter (fun b : Seed F => D < (answer b i).natAbs^2)

theorem mem_failures {F : Finset X} {P : Finset I} {answer : Seed F → I → ℤ}
    {D : ℕ} {b : Seed F} : b ∈ failures F P answer D ↔ ∃ i ∈ P, D < (answer b i).natAbs^2 := by
  simp [failures]

theorem uniform_union (tail : UniformTail.{u}) (F : Finset X) (P : Finset I)
    (T : I → Finset X) (a : I → X → ℤ) (answer : Seed F → I → ℤ)
    (eq : ∀ b i, answer b i = signedSum (T i) (a i) (extendSeed F b))
    (sub : ∀ i ∈ P, T i ⊆ F) (small : ∀ i ∈ P, ∀ x ∈ T i, |a i x| ≤ 1)
    (r D : ℕ) (cap : ∀ i ∈ P, 2 * (T i).card * r ≤ D) :
    2^r * (failures F P answer D).card ≤ 2 * P.card * 2^F.card := by
  let bad := fun i => univ.filter (fun b : Seed F => D < (answer b i).natAbs^2)
  calc
    _ ≤ 2^r * ∑ i ∈ P, (bad i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ P, 2^r * (bad i).card := mul_sum _ _ _
    _ ≤ ∑ _i ∈ P, 2 * 2^F.card := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (tail F _ (sub i hi) _ (small i hi) r)
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro b hb
      obtain ⟨m,h⟩ := mem_filter.mp hb
      rw [eq] at h
      exact mem_filter.mpr ⟨m,(cap i hi).trans_lt h⟩
    _ = 2 * P.card * 2^F.card := by simp [mul_assoc,mul_left_comm]

theorem high_probability {n g d c count total paths : ℕ}
    (log : n ≤ 2^g) (poly : paths ≤ n^d)
    (tail : 2^((d+c)*g+1) * count ≤ 2 * paths * total) :
    n^c * count ≤ total := by
  have h : 2 * (2^g)^d * ((2^g)^c * count) ≤ 2 * (2^g)^d * total := by
    rw [add_mul,pow_succ,pow_add, Nat.mul_comm d g, Nat.mul_comm c g, pow_mul,pow_mul] at tail
    apply le_trans _ (Nat.mul_le_mul_right total (Nat.mul_le_mul_left 2
      (poly.trans (Nat.pow_le_pow_left log d))))
    convert tail using 1
    ring
  have pos : 0 < 2 * (2^g)^d := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact (Nat.mul_le_mul_right count (Nat.pow_le_pow_left log c)).trans
    (Nat.le_of_mul_le_mul_left h pos)

end PathDiscrepancy
