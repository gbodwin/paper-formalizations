import DirectedFlowCutGap.PotentialBandGapCounts
import DirectedFlowCutGap.ShortPotentialBandFamily

/-! The executable family computes frequencies from successive cutovers.
Its construction visits the finitely many vertex breakpoints rather than
enumerating all shifts in the period. -/
namespace DirectedFlowCutGap.PotentialBandCut

variable {n period : Nat}

def fastFamily (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (period : Nat) :
    List (Finset (Fin n × Fin n)) :=
  (FloorFrequencyFamily.family (breaks potential period) period (gapFrequency potential period)).map
    (cut A potential period)

theorem fastFamily_eq (A : Vector (Vector Bool n) n) (potential : Fin n → Nat) (positive : 0 < period) :
    fastFamily A potential period = shortFamily A potential period := by
  unfold fastFamily shortFamily shortShifts FloorFrequencyFamily.family
  congr 1
  apply List.flatMap_congr
  intro k present
  rw [gap_frequency_eq positive ((Finset.mem_sort (· ≤ ·)).mp present)]

end DirectedFlowCutGap.PotentialBandCut
