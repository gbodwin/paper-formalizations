import OnlineReachabilityPreservers.BinaryOddMomentRows

/-! Two odd-power coordinates give the cubic block through cutoff five. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The binary cubic graph in a two-dimensional coordinate representation
of the larger field allows full exclusion through any cutoff up to five. -/
theorem binary_cubic_moment_rows (e k cutoff : ℕ) (positive : 0<e) (two : 2≤k)
    (twoCutoff : 2≤cutoff) (short : cutoff≤5)
    {layers slopes : ℕ} (long : 2≤layers) (layerRoom : layers≤2^e) (slopeRoom : slopes≤2^(2*e))
    (enough : min (min cutoff layers) slopes≤k) :
    let q := 2^(2*e)
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      BridgeFree (Before rows) cutoff ∧ (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  exact binary_odd_moment_rows e 2 k cutoff positive two twoCutoff (by simpa using short)
    long layerRoom slopeRoom enough

/-- The binary cubic block through a cutoff of at most five gives both
original budgets and all four original-average caps. -/
theorem exists_frozen_full_of_binary_cubic_moment {n p M e cutoff : ℕ}
    (positive : 0 < e) (twoCutoff : 2 ≤ cutoff) (short : cutoff ≤ 5) (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (layerRoom : frozenLowerWidth M p ≤ 2^e) (slopeRoom : frozenLowerWidth M n ≤ 2^(2*e))
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let rank := min (min cutoff width) degree
            let scale := (2^(2*e))^(rank-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  exact exists_frozen_full_of_binary_odd_moment (r := 2)
    positive twoCutoff (by simpa using short) hn hp denseV denseP layerRoom slopeRoom room

end OnlineReachabilityPreservers
