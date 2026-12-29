import PathDiscrepancy.SquareRows
import Mathlib.Data.Nat.Prime.Infinite

/-! It suffices to have the requisite prime interval on unboundedly
many scales. Choose the prime first and then the largest multiple of
four whose cube is at most that prime. -/
namespace PathDiscrepancy.Square
open Finset

theorem scales (n : ℕ) :
    ∃ q ≥ n, 8 < q ∧ ∃ h : ℕ, Nat.Prime (2*h+1) ∧
      (4*q)^3 ≤ 2*h+1 ∧ 2*h+1 ≤ 2*(4*q)^3 := by
  let r := n+9
  obtain ⟨p,le,prime⟩ := Nat.exists_infinite_primes ((4*r)^3)
  have big : 4*r ≤ p := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans le
  let good := (range (p+1)).filter (fun j => (4*j)^3 ≤ p)
  have first : r ∈ good := mem_filter.mpr ⟨mem_range.mpr (by omega),le⟩
  obtain ⟨q,mem,last⟩ := exists_max_image good id ⟨r,first⟩
  have b : r ≤ q := last r first
  have qg : 8 < q := by unfold r at *; omega
  have endpt : p < (4*(q+1))^3 := by
    by_contra! bad
    have k : 4*(q+1) ≤ p := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans bad
    exact Nat.not_succ_le_self _ (last (q+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩))
  have lim : (4*(q+1))^3 ≤ 2*(4*q)^3 := by
    have cap := Nat.pow_le_pow_left (show 8*(q+1) ≤ 9*q by omega) 3
    linarith only [cap,Nat.zero_le (q^3)]
  obtain ⟨h,e⟩ := prime.odd_of_ne_two (by unfold r at big; omega)
  exact ⟨q,by unfold r at b; omega,qg,h,e ▸ prime,
    (mem_filter.mp mem).2.trans_eq e, e.ge.trans (endpt.le.trans lim)⟩

end PathDiscrepancy.Square
