import OnlineReachabilityPreservers.TangleTotal

/-! The natural-number score uses exact division on every forest. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Tangle
open Finset SharedBins Raffle
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem rates (hp : 0 < p) (long : p ≤ mass rows) (i : longRows rows) :
    0 < lengthsOf rows i / (4*mass rows/p) ∧
    lengthsOf rows i / (4*mass rows/p) ≤ p := by
  let L := 4*mass rows/p
  have h : 0 < L := Nat.div_pos (by omega) hp
  have low : L < lengthsOf rows i := (mem_filter.mp i.property).2
  refine ⟨Nat.div_pos low.le h,?_⟩
  have hi : lengthsOf rows i ≤ mass rows :=
    single_le_sum (f := fun j => (rows j).length) (fun j _ => Nat.zero_le _) (mem_univ i.val)
  have bound : 4*mass rows < p*(L+1) := Nat.lt_mul_div_succ _ hp
  rw [mul_add,mul_one] at bound
  apply Nat.le_of_mul_le_mul_right _ h
  exact (Nat.div_mul_le_self _ L).trans (by omega)

theorem exact_division (hp : 0 < p) (long : p ≤ mass rows)
    {es : List (Step (longRows rows) (Fin n))} (simple : Forest es) :
    let r := fun i => lengthsOf rows i / (4*mass rows/p)
    factor r es * (seeds n p / factor r es) = seeds n p := by
  let r := fun i => lengthsOf rows i / (4*mass rows/p)
  have pos (i) : 0 < r i := (rates hp long i).1
  have div (i) : r i ∣ p.factorial :=
    Nat.dvd_factorial (pos i) (rates hp long i).2
  let _ : NeZero p.factorial := ⟨(Nat.factorial_pos p).ne'⟩
  have h := count (balanced pos div) simple
  exact Nat.mul_div_cancel' (show factor r es ∣ seeds n p from ⟨_,h.symm⟩)

end OnlineReachabilityPreservers.Tangle
