import DirectedFlowCutGap.PotentialBandBreaks

/-! Count each bucket by the distance to the next breakpoint. The
counting function scans the vertex cutovers, rather than all shifts. -/
namespace DirectedFlowCutGap.PotentialBandCut

variable {n period : Nat}

def nextCandidates (potential : Fin n → Nat) (period start : Nat) : Finset Nat :=
  (insert period (breaks potential period)).filter (start < ·)

private theorem next_nonempty {potential : Fin n → Nat} {start : Nat} (limited : start < period) :
    (nextCandidates potential period start).Nonempty :=
  ⟨period,Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,limited⟩⟩

def nextBreak (potential : Fin n → Nat) (period start : Nat) : Nat :=
  if limited : start < period then
    (nextCandidates potential period start).min' (next_nonempty limited)
  else start

theorem nextBreak_spec {potential : Fin n → Nat} {start : Nat} (limited : start < period) :
    nextBreak potential period start ∈ nextCandidates potential period start ∧
      ∀ x ∈ nextCandidates potential period start, nextBreak potential period start ≤ x := by
  unfold nextBreak
  rw [dite_eq_left limited]
  exact ⟨Finset.min'_mem _ _,fun x member => Finset.min'_le _ x member⟩

def gapFrequency (potential : Fin n → Nat) (period start : Nat) : Nat :=
  nextBreak potential period start-start

theorem gap_frequency_eq {potential : Fin n → Nat} (positive : 0 < period) {start : Nat}
    (listed : start ∈ breaks potential period) :
    gapFrequency potential period start = frequency potential period start := by
  have limited := break_lt positive listed
  let next := nextBreak potential period start
  have ⟨after,earliest⟩ := nextBreak_spec (potential := potential) limited
  have near := earliest period (Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,limited⟩)
  have proper := (Finset.mem_filter.mp after).2
  have fiber : ((Finset.range period).filter (fun shift => representative potential period shift = start)) =
      Finset.Ico start next := by
    ext shift
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    have choice := representative_spec potential period shift
    constructor
    · rintro ⟨inRange,selected⟩
      refine ⟨selected ▸ choice.2,?_⟩
      by_contra! crosses
      have candidate : next ∈ breaks potential period := by
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp after).1 with boundary | inside
        · exact False.elim (not_le_of_gt inRange (boundary ▸ crosses))
        · exact inside
      have tooSmall := below_representative candidate crosses
      rw [selected] at tooSmall
      omega
    · rintro ⟨began,before⟩
      refine ⟨before.trans_le near,?_⟩
      have atLeast := below_representative listed began
      apply le_antisymm _ atLeast
      by_contra! moved
      have later : representative potential period shift ∈ nextCandidates potential period start :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem choice.1,moved⟩
      have bound := earliest _ later
      omega
  unfold gapFrequency frequency
  rw [fiber,Nat.card_Ico]

end DirectedFlowCutGap.PotentialBandCut
