import OnlineReachabilityPreservers.FountainGrowth
import OnlineReachabilityPreservers.FountainHub

/-! On the disjoint union, every source needs at most eleven matches
at the width given by the mean path length. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset

theorem Ravel.width_of_length {n p L b : ℕ} {rows : Fin p → List (Fin n)}
    {i : Fin p} {x : Fin n} (pos : 0 < L) (len : (rows i).length ≤ b*L) :
    Ravel.width rows L i x ≤ b := by
  suffices Ravel.width rows L i x ≤ (∅ : Finset (Fin n)).card + (range b).card by simpa
  apply Ravel.cover
  rintro _ t ⟨_,_,_,_,_,_,_,end'⟩
  exact .inr (mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr
    ((List.idxOf_lt_length_of_mem end'.1.1).trans_le len)))

namespace Fountain
variable {m u M : ℕ}

theorem eleven (pos : 0 < m) (large : 22 ≤ u) (low : m*(8*u) ≤ M) :
    8*u ≤ 11*(M/count m m) := by
  have le : (8*u)/10 ≤ M/count m m := by
    apply (Nat.le_div_iff_mul_le (show 0 < count m m by unfold count; omega)).mpr
    calc
      (8*u)/10 * count m m ≤ (8*u)/10 * (10*m) :=
        Nat.mul_le_mul_left _ (by unfold count; omega)
      _ = m*((8*u)/10 * 10) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans low
  omega

theorem pointwise (pos : 0 < m) (large : 22 ≤ u) (low : m*(8*u) ≤ M)
    (f : Fin m → List (Fin m)) (len : ∀ i, (f i).length = 8*u)
    (j : Fin (count m m)) (x : Fin (size m m)) :
    Ravel.width (family m f) (M/count m m) j x ≤ 11 := by
  have room' := eleven pos large low
  by_cases main : j = name m P
  · subst j
    exact (shared f x).trans (by decide)
  apply Ravel.width_of_length (by omega)
  refine le_trans ?_ room'
  unfold family
  rw [List.length_map]
  rcases e : (numbering m m).symm j with (⟨i,d⟩|z)|i
  · simp [sumListRows,rows]; omega
  · have h := congrArg (numbering m m) e
    rw [Equiv.apply_symm_apply] at h
    exact (main (h.trans (congrArg (numbering m m) (congrArg Sum.inl
      (congrArg Sum.inr (Subsingleton.elim z 0)))))).elim
  simp [sumListRows,len]

theorem light (pos : 0 < m) (large : 22 ≤ u) (low : m*(8*u) ≤ M)
    (f : Fin m → List (Fin m)) (well : ∀ i, f i ≠ [] ∧ (f i).Nodup)
    (len : ∀ i, (f i).length = 8*u) (mass' : M = ∑ j, (family m f j).length) :
    Ravel.load (family m f) (M/count m m) ≤ 11*M := by
  have h := sum_le_sum (s := pieceIncidences (family m f) univ)
    (fun a _ => pointwise pos large low f len a.1 a.2)
  rw [sum_const,smul_eq_mul,pieceIncidences_card (fun j => (simple f well j).2),← mass',mul_comm] at h
  exact h

end Fountain
end OnlineReachabilityPreservers
