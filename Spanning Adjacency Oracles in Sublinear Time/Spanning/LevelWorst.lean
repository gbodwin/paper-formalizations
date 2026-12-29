import Spanning.LevelUnitClock
import Spanning.LevelAllReal

namespace Spanning.Levels
open Finset
variable {n k A B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {r ρ : K}

theorem limit_units (I : Input n) (hp : 1 ≤ ρ) (k j : ℕ) :
    ((workUnits I k (amount I ρ j) * unitsCost n j:ℕ):K) ≤ totalLimit I k j ρ := by
  rw [Nat.cast_mul,unitsCost,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (((k+1)*n+(k+1)*slots I ρ j:ℕ):K) ≤ _
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (slot_budget I hp j) (by positivity))

theorem time_on_all (I : Input n) (hn : 2 ≤ n)
    (hr : 1 ≤ r) (er : r^(k+1) = n) (hp : 1 ≤ ρ) (a : Encodes ρ n A B) :
    let j := Nat.clog 2 n*100
    let m := counts I j A B
    let bound := (timeFactor n k j:K)*(n+I.graph.card/ρ)
    (∃ b : ℕ, (b:K) ≤ bound ∧ Fintype.card (Toss I k j m) = 2^b) ∧
      ∀ (z : Toss I k j m) (u : Requests n), ((numerical I k j A B z u).steps:K) ≤ bound := by
  intro j m bound
  have eq : amount I ρ j = m := encoded_rows a I
  have b := limit_units I hp k j
  rw [eq] at b
  have f := time_scale I hn hp k j
  constructor
  · obtain ⟨d,v,t⟩ := higher_tape I k j m
    refine ⟨d,?_ , t⟩
    have g : d ≤ workUnits I k m*unitsCost n j :=
      v.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
    exact (Nat.cast_le.mpr g).trans (b.trans ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans f))
  · intro z u
    obtain ⟨_,t,_⟩ := compute_threshold (bit_width n) hr er
    change (↑((machine I k j (computeThreshold n k j).val m z u).steps+
      ((computeThreshold n k j).steps+18*n+12*(j+1))) : K) ≤ _
    rw [Nat.cast_add,show (computeThreshold n k j).steps+18*n+12*(j+1) = preparation n k j from t]
    exact (add_le_add ((Nat.cast_le.mpr (machine_bound hn _ z u)).trans b) le_rfl).trans f

end Spanning.Levels
