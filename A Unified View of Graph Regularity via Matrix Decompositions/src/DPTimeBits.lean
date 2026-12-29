import DPTimeWeights
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast GraphRegularity.Cost GraphRegularity.Dynamic
variable {V : Type} [Fintype V]
variable {A : Mat V} {τ : ℝ} {Q : Mat V → Cut V} {κ b : ℕ}

/-- Applies to every partial sum, not only the final rectangle. -/
theorem subset_sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Bits b (f i)) (S : Finset I) :
    Bits (Fintype.card I * (b+1)) (∑ i ∈ S, f i) := by
  rw [show S = univ.filter (fun i => i ∈ S) by ext; simp,sum_filter]
  apply Bits.sum
  intro i
  split
  · exact h i
  · exact Bits.zero

def scoreBits (n b : ℕ) := n*n*(b+1)

theorem score_bits (ha : ∀ p, Bits b (A p)) (S : Finset V) (u : Bool) :
    Bits (scoreBits (Fintype.card V) b) (signed u (Dynamic.score A S)) := by
  have z : Bits (scoreBits (Fintype.card V) b) (Dynamic.score A S) := by
    unfold scoreBits Dynamic.score rect
    rw [← Fintype.card_prod]
    apply Bits.sum
    intro p
    split
    · exact ha p
    · exact Bits.zero
  unfold signed
  split
  · exact z
  · exact z.neg

omit [Fintype V] in
theorem binary_bits (h : Loops.Binary A) (p : V × V) : Bits 0 (A p) := by
  rcases h.2 p with e|e
  · rw [e]; exact Bits.zero
  · rw [e]; exact Bits.one

theorem tol_bits {ε : ℝ} {e : ℕ} (ha : ∀ p, Bits b (A p)) (he : Bits e ε) :
    Bits (e + (scoreBits (Fintype.card V) b + 2) + 2*(4*κ+1)) (tol κ ε (Calibrated.m A)) := by
  have t : Bits (scoreBits (Fintype.card V) b) (total A) := by
    simpa only [Fintype.card_prod,scoreBits,total] using Bits.sum ha
  have d : Bits (2*(4*κ+1)) (2 * (4*(κ:ℝ)+1)) := by
    exact_mod_cast Bits.nat (Nat.le_refl (2*(4*κ+1)))
  have two : Bits 2 (2:ℝ) := by exact_mod_cast Bits.nat (Nat.le_refl 2)
  exact (he.mul (t.div two)).div d

def sumBits (n : ℕ) := n*(vertexBits n + 1)
def gridBound (n : ℕ) := 1 + 2*n*n
def ratioBits (n : ℕ) := gridBound n + sumBits n + sumBits n

variable [Nonempty V] {D : Output V}

theorem part_bits (hd : initial A τ Q κ = some D) (S : Finset V) (i : Fin D.len × Bool) :
    Bits (sumBits (Fintype.card V)) (part D.e D.mask S i) := by
  apply subset_sum
  intro v
  unfold g
  split_ifs <;> first | exact initial_weights hd v | exact Bits.zero

theorem grid_bound (ht : 0 < τ) (hd : initial A τ Q κ = some D) :
    resolution D.len (height (tree V)) ≤ gridBound (Fintype.card V) := by
  have f := fast_record A τ Q κ ht
  rw [hd] at f
  have h : height (tree V) ≤ Fintype.card V :=
    (balanced (V := V)).choose_spec.2.2.trans
      (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le))
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 f.2.1) h) _

theorem key_bits (ht : 0 < τ) (hd : initial A τ Q κ = some D)
    (U S : Finset V) (i : Fin D.len × Bool) :
    let n := Fintype.card V
    let d := resolution D.len (height (tree V))
    let y := part D.e D.mask S i
    let x := part D.e D.mask U i
    let k := code (g D.e D.mask) d U S
    Bits (sumBits n) x ∧ Bits (sumBits n) y ∧ Bits (gridBound n + sumBits n) (d*y) ∧
    Bits (ratioBits n) (d*y/x) ∧ k.1.val ≤ n ∧ (k.2 i).val ≤ gridBound n ∧
    Fintype.card (Fin D.len × Bool) ≤ 2*n := by
  intro n d y x k
  have f := fast_record A τ Q κ ht
  rw [hd] at f
  have gx := part_bits hd U i
  have gy := part_bits hd S i
  have gb := grid_bound ht hd
  have z := (Bits.nat gb).mul gy
  refine ⟨gx,gy,z,z.div gx,S.card_le_univ,?_,?_⟩
  · exact (Nat.le_of_lt_succ (k.2 i).isLt).trans gb
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
    exact Nat.mul_le_mul_left _ f.2.1

end GraphRegularity.DPTime
