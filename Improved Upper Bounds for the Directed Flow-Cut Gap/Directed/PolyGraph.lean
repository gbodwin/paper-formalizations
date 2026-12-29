import Directed.PolyCheck
namespace Directed.Poly
open Maker Height Finset Adaptive
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {B L : ℚ} {u : V → ℚ} {a b : V}

def power (n : ℕ) (L : ℚ) := radius (n+1) (coeffBits n L)
def ceiling (n : ℕ) (L : ℚ) := 2^power n L
def size (n : ℕ) (L : ℚ) := packetBits n (power n L)
def rowSet (G : V → V → Prop) [DecidableRel G] (U : Finset V) (a b : V) :=
  Rational.essential (active G U a b)

omit [Fintype V] in
theorem entries (R : Finset (Finset V)) : ∀ i j, UnitEntry (matrix R i j) := by
  rintro (i|S) j <;> simp only [matrix,Sum.elim_inl,Sum.elim_inr] <;>
    split <;> simp [UnitEntry]

theorem graph_stop (R : Finset (Finset V)) (U : Finset V) (u : V → ℚ)
    (h : Small (coeffBits (Fintype.card V) L) (4*B)) :
    index R U B u ≤ ceiling (Fintype.card V) L :=
  stop_bound _ _ (entries R) (matrix_bound R h).rhs (matrix_bound R h).cost

theorem feasible_seed (hu : ∀ x, 0 ≤ lift u x) (hc : ∀ x ∈ U, lift u x ≤ B)
    (hf : Far G (lift u) a b) (hb : (0:ℝ) ≤ B) :
    let R := rowSet G U a b
    LP.Primal (matrix R) (rhs R B) (seed U u) := by
  intro R
  constructor
  · intro j
    unfold seed
    split
    · exact (Rat.cast_nonneg (K:=ℝ)).mp (hu j)
    exact le_rfl
  intro i
  apply (Rat.cast_le (K:=ℝ)).mp
  simp only [Fair.cast_sum,Rat.cast_mul]
  cases i with
  | inl j =>
    simp [matrix,rhs,seed,cond_cast,ite_mul]
    split
    · rename_i h
      have t := hc j h
      unfold lift at t
      linarith
    positivity
  | inr S =>
    obtain ⟨hs,hcan⟩ := (mem_filter.mp (mem_filter.mp S.property).1).2
    have eq : ∑ x ∈ S.val, ((seed U u x):ℝ) = ∑ x ∈ S.val, lift u x := by
      apply sum_congr rfl
      intro x hx
      simp [seed,hs hx,lift]
    simpa [matrix,rhs,cond_cast,ite_mul,sum_ite_mem,eq] using hf S.val hcan

def Certified (R : Finset (Finset V)) (U : Finset V) (B L : ℚ) (u : V → ℚ) : Prop :=
  let n := Fintype.card V
  ∀ l : (V ⊕ ↥R) ↪ Word (n+1), ∃ p : Packet V n (power n L),
    check (matrix R) (rhs R B) (fun _ => -1) l p = true ∧
    readX p = best R U B u ∧ (supp (readY l p.2)).card ≤ n

theorem certificate (hu : ∀ x, 0 ≤ lift u x) (hc : ∀ x ∈ U, lift u x ≤ B)
    (hf : Far G (lift u) a b) (hb : (0:ℝ) ≤ B)
    (h : Small (coeffBits (Fintype.card V) L) (4*B)) :
    Certified (rowSet G U a b) U B L u := by
  let R := rowSet G U a b
  have dual : LP.Dual (matrix R) (fun _ => -1) (fun _ => 0) := by simp [LP.Dual]
  exact fun l => complete (feasible_seed hu hc hf hb) dual (entries R)
    (matrix_bound R h).rhs (matrix_bound R h).cost l

omit [LinearOrder V] in
theorem labels (R : Finset (Finset V)) :
    Nonempty ((V ⊕ ↥R) ↪ Word (Fintype.card V+1)) := label_exists _ (row_count R)
end Directed.Poly
