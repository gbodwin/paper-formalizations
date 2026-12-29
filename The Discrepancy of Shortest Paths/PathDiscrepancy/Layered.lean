import PathDiscrepancy.Trace
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert

/-! Section 5.1, equation (5.1). Ordered pairs, including diagonal terms.
All estimates are integral and explicit. -/
namespace PathDiscrepancy
open Finset

/-- Group the harmonic sum into dyadic intervals. -/
theorem harmonic (f : ℕ → ℕ) (B : ℕ) (bound : ∀ i, (i+1) * f i ≤ B)
    (k : ℕ) : ∑ i ∈ range (2^k), f i ≤ (k+1) * B := by
  induction k with
  | zero => simpa using bound 0
  | succ k ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have h : ∑ i ∈ range (2^k), f (2^k + i) ≤ B := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
      rw [mul_sum]
      calc
        _ ≤ ∑ _i ∈ range (2^k), B := by
          refine sum_le_sum fun i _ => ?_
          exact le_trans (Nat.mul_le_mul_right _ (by omega : 2^k ≤ 2^k+i+1)) (bound _)
        _ = _ := by simp
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih h

def gap (i j : ℕ) : ℕ := i - j + (j - i)

variable {V I : Type*}

/-- Fix u on one row. Each positive gap permits at most two layer positions.
No estimate on the number of other rows is hidden in this counting step. -/
theorem layer_sum (S : Finset V) (layer : V → ℕ) (L k D : ℕ)
    (levels : ∀ v ∈ S, layer v < L) (size : L ≤ 2^k)
    (inj : ∀ v ∈ S, ∀ w ∈ S, layer v = layer w → v = w)
    (u : V) (hu : u ∈ S) (m : V → ℕ) (diag : m u ≤ D)
    (co : ∀ v ∈ S, gap (layer u) (layer v) * m v ≤ L) :
    ∑ v ∈ S, m v ≤ 2 * (k+1) * L + D := by
  let d := fun v => gap (layer u) (layer v)
  let F := fun a => S.filter (fun v => d v = a)
  have rangeBound : ∀ v ∈ S, d v ∈ range (2^k + 1) := by
    intro v hv
    have h := levels v hv
    have g := levels u hu
    rw [mem_range]
    unfold d gap
    omega
  have h0 : F 0 = {u} := by
    ext v
    simp only [F, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, e⟩
      apply inj v hv u hu
      unfold d gap at e
      omega
    · rintro rfl
      exact ⟨hu, by simp [d, gap]⟩
  have cap : ∀ a, (F a).card ≤ 2 := by
    intro a
    let T : Finset ℕ := {layer u - a, layer u + a}
    have ht : T.card ≤ 2 := by
      apply (card_insert_le _ _).trans
      simp
    apply le_trans _ ht
    apply card_le_card_of_injOn layer
    · intro x hx
      have e := (mem_filter.mp hx).2
      change layer x ∈ T
      simp only [T, mem_insert, mem_singleton]
      unfold d gap at e
      omega
    · intro x hx y hy e
      exact inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 e
  let f := fun i => ∑ v ∈ F (i+1), m v
  have bound : ∀ i, (i+1)*f i ≤ 2*L := by
    intro i
    unfold f
    rw [mul_sum]
    calc
      _ ≤ ∑ _v ∈ F (i+1), L := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨hmem, he⟩ := mem_filter.mp hv
        rw [← he]
        exact co v hmem
      _ = (F (i+1)).card * L := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (cap _)
  rw [← sum_fiberwise_of_maps_to rangeBound m, sum_range_succ']
  change (∑ i ∈ range (2^k), f i) + (∑ v ∈ F 0, m v) ≤ _
  rw [h0, sum_singleton]
  have hh := harmonic f _ bound k
  rw [show 2*(k+1)*L = (k+1)*(2*L) by ring]
  exact Nat.add_le_add hh diag

variable [DecidableEq V]

def bitMatrix (row : I → Finset V) (i : I) (x : V) : ℕ :=
  if x ∈ row i then 1 else 0

def traceOne (P : Finset I) (S : Finset V) (row : I → Finset V) :=
  ∑ u ∈ S, gram P (bitMatrix row) u u

def traceTwo (P : Finset I) (S : Finset V) (row : I → Finset V) :=
  ∑ u ∈ S, ∑ v ∈ S, gram P (bitMatrix row) u v * gram P (bitMatrix row) v u

/-- The combinatorial inputs of Lemma 3.9 at a fixed size. The product form
of the codegree hypothesis also covers u=v since then the gap is zero. -/
structure LayeredInput (P : Finset I) (S : Finset V) (row : I → Finset V)
    (layer : V → ℕ) (L D : ℕ) : Prop where
  inside : ∀ i ∈ P, row i ⊆ S
  length : ∀ i ∈ P, (row i).card = L
  levels : ∀ v ∈ S, layer v < L
  inj : ∀ i ∈ P, ∀ v ∈ row i, ∀ w ∈ row i, layer v = layer w → v = w
  diag : ∀ u ∈ S, gram P (bitMatrix row) u u ≤ D
  pair : ∀ i ∈ P, ∀ u ∈ row i, ∀ v ∈ row i,
    gap (layer u) (layer v) * gram P (bitMatrix row) u v ≤ L

variable {P : Finset I} {S : Finset V} {row : I → Finset V} {layer : V → ℕ} {L D : ℕ}

theorem LayeredInput.trace (h : LayeredInput P S row layer L D) :
    traceOne P S row = P.card * L := by
  unfold traceOne
  rw [← Nat.cast_id P.card]
  apply trace_incidence
  · intro i _ x _
    unfold bitMatrix
    split <;> simp
  · intro i hi
    rw [← sum_subset (h.inside i hi) (fun x _ hn => by simp [bitMatrix, hn])]
    calc
      _ = ∑ _x ∈ row i, (1 : ℕ) :=
        sum_congr rfl fun x hx => by simp [bitMatrix, hx]
      _ = L := by simp [h.length i hi]

/-- Equation (5.1), keeping the diagonal as a separate D per incidence. -/
theorem LayeredInput.traceSq (h : LayeredInput P S row layer L D)
    (k : ℕ) (size : L ≤ 2^k) :
    traceTwo P S row ≤ P.card * (L * (2 * (k+1) * L + D)) := by
  let A := bitMatrix row
  rw [traceTwo, trace_square, show P.card * (L * (2 * (k+1) * L + D)) =
    ∑ _i ∈ P, L * (2 * (k+1) * L + D) by simp]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_subset (h.inside i hi) (fun x _ hn => by simp [bitMatrix, hn])]
  calc
    _ ≤ ∑ _u ∈ row i, (2 * (k+1) * L + D) := by
      refine sum_le_sum fun u hu => ?_
      rw [← sum_subset (h.inside i hi) (fun x _ hn => by simp [bitMatrix, hn])]
      apply le_trans _ (layer_sum (row i) layer L k D (fun v hv =>
        h.levels v (h.inside i hi hv)) size (h.inj i hi) u hu
        (gram P A u) (h.diag _ (h.inside i hi hu)) (h.pair i hi u hu))
      exact sum_le_sum fun v hv => by simp [A, bitMatrix, hu, hv]
    _ = _ := by simp [h.length i hi]

/-- When the number of rows dominates n(k+1) and nD ≤ CpL, one obtains
n tr(M²) ≤ (C+2) tr(M)². No hidden asymptotic constants. -/
theorem LayeredInput.ratio (h : LayeredInput P S row layer L D)
    (k C : ℕ) (size : L ≤ 2^k) (many : S.card * (k+1) ≤ P.card)
    (degree : S.card * D ≤ C * (P.card * L)) :
    S.card * traceTwo P S row ≤ (C+2) * (traceOne P S row)^2 := by
  rw [h.trace]
  apply (Nat.mul_le_mul_left _ (h.traceSq k size)).trans
  calc
    _ = P.card * L * (2 * (S.card * (k+1)) * L + S.card * D) := by ring
    _ ≤ P.card * L * (2 * P.card * L + C * (P.card * L)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ many)) degree)
    _ = _ := by ring

end PathDiscrepancy
