import PathDiscrepancy.SquareSelect
import PathDiscrepancy.SquarePrimes

namespace PathDiscrepancy.Square
open Finset

variable {q h B : ℕ} {P : Finset Tag}

theorem row_info (pos : 0 < q) (hi : P ⊆ first (q^2) ∪ second (q^2))
    (l : Tag) (m : l ∈ P) :
    (0 < l.1.1 ∧ l.1.1*((row (side (q^2)) l).card - 1) < (4*q)^6) ∧
    (∃ p, row (side (q^2)) l =
      (range (row (side (q^2)) l).card).image (atStep (side (q^2)) l p)) ∧
    (4*q)^4 ≤ 32*((row (side (q^2)) l).card-1) ∧
    (row (side (q^2)) l).card ≤ 32*(4*q)^4 := by
  obtain ⟨⟨a,_,cop⟩,lo,up⟩ := lengths (Nat.pow_pos pos) (hi m)
  have p : 0 < (q^2)^2 := Nat.pow_pos (Nat.pow_pos pos)
  obtain ⟨w,e⟩ := span a cop (card_pos.mp (by omega :
    0 < (row (side (q^2)) l).card))
  have s : side (q^2) = (4*q)^6 := by unfold side; ring
  have k : (4*q)^4 = 256*(q^2)^2 := by ring
  rw [← s,k]
  exact ⟨⟨a,(Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt w⟩,e,by omega,by omega⟩

theorem color (large : 32 < 4*q) (prime : Nat.Prime (2*h+1))
    (lo : (4*q)^3 ≤ 2*h+1) (up : 2*h+1 ≤ 2*(4*q)^3)
    (hi : P ⊆ first (q^2) ∪ second (q^2)) (cnt : P.card = (side (q^2))^2)
    (cap : B*((32+1)^2+1)^3 < (4*q)^3) :
    ∃ c, B*(RMS.squares P (row (side (q^2))) (sites (side (q^2))) c)^3 < P.card^4 := by
  classical
  let N := side (q^2)
  have spec := row_info (by omega : 0 < q) hi
  have can (l : Tag) : ∃ p, l ∈ P →
      row N l = (range (row N l).card).image (atStep N l p) := by
    by_cases e : l ∈ P
    · obtain ⟨p,b⟩ := (spec l e).2.1
      exact ⟨p,fun _ => b⟩
    exact ⟨(0,0),fun m => (e m).elim⟩
  choose start good using can
  have equal : (sites N).card = P.card := (size_sites N).trans cnt.symm
  rw [← equal]
  exact PointLine.full_columns P (sites N) (row N) Prod.fst
    (fun l => atStep N l (start l)) (fun l => (start l).1) (fun l => l.1.1)
    (fun l => (row N l).card) h (4*q) 32 B large prime lo up
    (fun _ _ => filter_subset _ _) good (fun _ _ _ _ => rfl)
    (fun i m => (spec i m).1) (fun i m => (spec i m).2.2)
    (by rw [cnt]; unfold side; ring) equal cap

end PathDiscrepancy.Square
