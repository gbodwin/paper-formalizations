import OnlineReachabilityPreservers.HalfSixJointPhaseCharge

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

/-- A comparison survives precisely when its terminal residue has
room for the whole comparison within the terminal block. -/
theorem mem_comparisonSurvivalPhaseResidues_iff_terminal {L a b : ℕ} (positive : 0 < L)
    (ordered : a ≤ b) (s : Fin L) :
    s.val ∈ comparisonSurvivalPhaseResidues L a b ↔ min L (b-a) ≤ (b+s.val)%L := by
  let gap := b-a
  have firstLt := Nat.mod_lt (a+s.val) positive
  have lastLt := Nat.mod_lt (b+s.val) positive
  have shifted : b+s.val = (a+s.val)+gap := by dsimp only [gap]; omega
  have endResidue : (b+s.val)%L = ((a+s.val)%L+gap)%L := by
    rw [Nat.mod_add_mod (a+s.val) L gap,← shifted]
  rw [mem_comparisonSurvivalPhaseResidues_iff positive ordered]
  have crossing := (phasedComparison_crosses_iff_mem_residues positive ordered s).not
  rw [not_ne_iff, mem_Ico, not_and_or] at crossing
  rw [crossing]
  change ¬ L-min L gap ≤ (a+s.val)%L ∨ ¬ (a+s.val)%L < L ↔ min L gap ≤ (b+s.val)%L
  by_cases wide : L ≤ gap
  · rw [min_eq_left wide]
    omega
  · have short := Nat.lt_of_not_ge wide
    rw [min_eq_right short.le, endResidue]
    by_cases wraps : L ≤ (a+s.val)%L+gap
    · rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt (show (a+s.val)%L+gap-L < L by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge wraps)]
      omega

theorem card_comparisonSurvivalPhaseResidues {L a b : ℕ} (positive : 0 < L)
    (ordered : a ≤ b) :
    (comparisonSurvivalPhaseResidues L a b).card = L-min L (b-a) := by
  let survive := comparisonSurvivalPhaseResidues L a b
  let cross := univ.filter fun s : Fin L => (a+s.val)/L ≠ (b+s.val)/L
  have count := card_common_phases_with_residue_in 0 positive survive
    (fun _ on => comparisonSurvivalPhaseResidues_lt on)
  have phases :
      (univ.filter fun s : Fin L => (0+s.val)%L ∈ survive) = univ \ cross := by
    ext s
    simp only [cross, mem_filter, mem_univ, true_and, Nat.zero_add, Nat.mod_eq_of_lt s.isLt, mem_sdiff]
    exact (mem_comparisonSurvivalPhaseResidues_iff positive ordered s).trans not_ne_iff.symm
  rw [phases,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at count
  rw [← count]
  exact congrArg (L-·) (phasedComparison_crossing_count positive ordered)

/-- The largest number of phases in which any one eligible reverse
comparison survives inside this target group. -/
noncomputable def halfSixGroupMaximumReverseSurvival {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (h : Fin c) (s : Fin L) : ℕ :=
  (univ.filter fun j => j ≠ i ∧ group j = h).sup fun j =>
    match halfSixClosestReversePredecessor rows fixed i x s j with
    | none => 0
    | some rank => L-min L ((rows j).idxOf x-rank)

private theorem halfSixGroupMaximumReverseSurvival_le {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (h : Fin c) (s : Fin L) :
    halfSixGroupMaximumReverseSurvival rows fixed group i x h s ≤ L := by
  apply Finset.sup_le
  intro j _
  split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

/-- The union includes each target row's phase set, so the maximum
individual survival count is a lower bound for every choice of origins. -/
theorem halfSixGroupMaximumReverseSurvival_le_card {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (h : Fin c) (s : Fin L) :
    halfSixGroupMaximumReverseSurvival rows fixed group i x h s ≤
      (halfSixGroupReverseSurvivalPhases rows fixed group i x h s).card := by
  apply Finset.sup_le
  intro j on
  cases eq : halfSixClosestReversePredecessor rows fixed i x s j with
  | none => exact Nat.zero_le _
  | some rank =>
    have order := Nat.add_le_add_right (halfSixClosestReversePredecessor_lt eq).le (fixed j).val
    have count := card_comparisonSurvivalPhaseResidues (Nat.zero_lt_of_lt s.isLt) order
    rw [Nat.add_sub_add_right] at count
    change L-min L ((rows j).idxOf x-rank) ≤ _
    rw [← count]
    apply card_le_card
    intro u active
    exact mem_biUnion.mpr ⟨j, on, by rw [eq]; exact active⟩

/-- When all eligible reverses share their terminal residue, the
survival set is the terminal interval of the longest survival count. -/
theorem mem_halfSixGroupReverseSurvivalPhases_iff_of_aligned_ends {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (h : Fin c) (s terminal t : Fin L)
    (aligned : ∀ j, j ≠ i → group j = h →
      ∀ rank, halfSixClosestReversePredecessor rows fixed i x s j = some rank →
        ((rows j).idxOf x+(fixed j).val)%L = terminal.val) :
    t.val ∈ halfSixGroupReverseSurvivalPhases rows fixed group i x h s ↔
      L-halfSixGroupMaximumReverseSurvival rows fixed group i x h s ≤ (terminal.val+t.val)%L := by
  let targets := univ.filter fun j => j ≠ i ∧ group j = h
  let survival j := match halfSixClosestReversePredecessor rows fixed i x s j with
    | none => 0
    | some rank => L-min L ((rows j).idxOf x-rank)
  let width := targets.sup survival
  have pos : 0 < L := s.isLt.pos
  have localSet {j : Fin r} (on : j ∈ targets) {rank : ℕ}
      (chosen : halfSixClosestReversePredecessor rows fixed i x s j = some rank) (t : Fin L) :
      t.val ∈ comparisonSurvivalPhaseResidues L (rank+(fixed j).val) ((rows j).idxOf x+(fixed j).val) ↔
        L-survival j ≤ (terminal.val+t.val)%L := by
    have terminalEq := aligned j (mem_filter.mp on).2.1 (mem_filter.mp on).2.2 rank chosen
    have order := Nat.add_le_add_right (halfSixClosestReversePredecessor_lt chosen).le (fixed j).val
    rw [mem_comparisonSurvivalPhaseResidues_iff_terminal pos order, Nat.add_sub_add_right,
      ← Nat.mod_add_mod ((rows j).idxOf x+(fixed j).val) L t.val, terminalEq]
    simp only [survival, chosen]
    rw [Nat.sub_sub_self (min_le_left _ _)]
  change t.val ∈ halfSixGroupReverseSurvivalPhases rows fixed group i x h s ↔
    L-width ≤ (terminal.val+t.val)%L
  constructor
  · intro on
    obtain ⟨j, chosen, active⟩ := mem_biUnion.mp on
    cases eq : halfSixClosestReversePredecessor rows fixed i x s j with
    | none => simp only [eq, notMem_empty] at active
    | some rank =>
      rw [eq] at active
      exact (Nat.sub_le_sub_left (le_sup chosen) L).trans ((localSet chosen eq t).mp active)
  · intro through
    have residueLt := Nat.mod_lt (terminal.val+t.val) pos
    have nonzero : 0 < width := by omega
    have nonempty : targets.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro empty
      have zero : width = 0 := by simp [width, empty]
      omega
    obtain ⟨j, on, maximal⟩ := Finset.exists_mem_eq_sup targets nonempty survival
    cases eq : halfSixClosestReversePredecessor rows fixed i x s j with
    | none =>
      have zero : width = 0 := by simpa only [width, survival, eq] using maximal
      omega
    | some rank =>
      apply mem_biUnion.mpr
      refine ⟨j, on, ?_⟩
      rw [eq]
      exact (localSet on eq t).mpr (by simpa only [← maximal] using through)

/-- If the eligible reverse comparisons end at one common residue
after translating their row origins, their survival phase sets are
nested. Their union then has the largest individual survival count. -/
theorem card_halfSixGroupReverseSurvivalPhases_eq_max_of_aligned_ends {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (h : Fin c) (s terminal : Fin L)
    (aligned : ∀ j, j ≠ i → group j = h →
      ∀ rank, halfSixClosestReversePredecessor rows fixed i x s j = some rank →
        ((rows j).idxOf x+(fixed j).val)%L = terminal.val) :
    (halfSixGroupReverseSurvivalPhases rows fixed group i x h s).card =
      halfSixGroupMaximumReverseSurvival rows fixed group i x h s := by
  let width := halfSixGroupMaximumReverseSurvival rows fixed group i x h s
  have pos : 0 < L := s.isLt.pos
  have widthLe : width ≤ L := halfSixGroupMaximumReverseSurvival_le rows fixed group i x h s
  let phases := halfSixGroupReverseSurvivalPhases rows fixed group i x h s
  let allowed := Ico (L-width) L
  have allowedLt : ∀ p ∈ allowed, p < L := fun _ on => (mem_Ico.mp on).2
  have phaseCount := card_common_phases_with_residue_in 0 pos phases
    (fun _ on => halfSixGroupReverseSurvivalPhases_lt on)
  have allowedCount := card_common_phases_with_residue_in terminal.val pos allowed allowedLt
  have identification :
      (univ.filter fun t : Fin L => (0+t.val)%L ∈ phases) =
      univ.filter fun t : Fin L => (terminal.val+t.val)%L ∈ allowed := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Nat.zero_add, Nat.mod_eq_of_lt t.isLt]
    rw [mem_halfSixGroupReverseSurvivalPhases_iff_of_aligned_ends rows fixed group i x h s terminal t aligned, mem_Ico]
    exact (and_iff_left (Nat.mod_lt _ pos)).symm
  rw [identification, allowedCount] at phaseCount
  rw [← phaseCount]
  simp only [allowed, Nat.card_Ico, Nat.sub_sub_self widthLe]
  rfl

/-- For one source incidence and phase, the target group can attain
the maximum individual survival count by aligning its terminal
ranks. The construction preserves the source origin and every
origin with no eligible reverse in the target group. -/
theorem exists_origins_attaining_halfSixGroupMaximumReverseSurvival {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (i : Fin r) (x : Fin n) (h : Fin c) (s : Fin L) :
    ∃ tuned : Fin r → Fin L, tuned i = fixed i ∧
      (∀ j, group j ≠ h ∨ halfSixClosestReversePredecessor rows fixed i x s j = none →
        tuned j = fixed j) ∧
      (halfSixGroupReverseSurvivalPhases rows tuned group i x h s).card =
        halfSixGroupMaximumReverseSurvival rows fixed group i x h s ∧
      ∀ other : Fin r → Fin L, other i = fixed i →
        (halfSixGroupReverseSurvivalPhases rows tuned group i x h s).card ≤
          (halfSixGroupReverseSurvivalPhases rows other group i x h s).card := by
  have pos : 0 < L := s.isLt.pos
  let tuneRank (j : Fin r) : ℕ := L-(rows j).idxOf x%L
  let tuned (j : Fin r) : Fin L :=
    if j ≠ i ∧ group j = h ∧ halfSixClosestReversePredecessor rows fixed i x s j ≠ none then
      ⟨tuneRank j%L, Nat.mod_lt _ pos⟩
    else fixed j
  have sourceSame : tuned i = fixed i := by simp [tuned]
  have unusedSame j (unused : group j ≠ h ∨ halfSixClosestReversePredecessor rows fixed i x s j = none) :
      tuned j = fixed j := by
    rcases unused with outside | noReverse <;> simp [tuned, *]
  have terminal (j : Fin r) (apart : j ≠ i) (inside : group j = h)
      (eligible : halfSixClosestReversePredecessor rows fixed i x s j ≠ none) :
      ((rows j).idxOf x+(tuned j).val)%L = (⟨0,pos⟩ : Fin L).val := by
    have selection : (tuned j).val = tuneRank j%L := by simp [tuned,apart,inside,eligible]
    have rankLt := Nat.mod_lt ((rows j).idxOf x) pos
    have adjustment : (rows j).idxOf x%L+tuneRank j = L := by
      dsimp only [tuneRank]
      omega
    rw [selection, Nat.add_mod_mod, ← Nat.mod_add_mod ((rows j).idxOf x) L (tuneRank j),
      adjustment, Nat.mod_self]
  have unchanged (other : Fin r → Fin L) (same : other i = fixed i) j :
      halfSixClosestReversePredecessor rows other i x s j =
        halfSixClosestReversePredecessor rows fixed i x s j := by
    change halfSixClosestReversePredecessor rows (fun _ => other i) i x s j =
      halfSixClosestReversePredecessor rows (fun _ => fixed i) i x s j
    rw [same]
  have maximum (other : Fin r → Fin L) (same : other i = fixed i) :
      halfSixGroupMaximumReverseSurvival rows other group i x h s =
        halfSixGroupMaximumReverseSurvival rows fixed group i x h s := by
    simp only [halfSixGroupMaximumReverseSurvival, unchanged other same]
  have attains : (halfSixGroupReverseSurvivalPhases rows tuned group i x h s).card =
      halfSixGroupMaximumReverseSurvival rows fixed group i x h s := by
    have aligned j (apart : j ≠ i) (inside : group j = h) rank
        (chosen : halfSixClosestReversePredecessor rows tuned i x s j = some rank) :
        ((rows j).idxOf x+(tuned j).val)%L = (⟨0,pos⟩ : Fin L).val := by
      rw [unchanged tuned sourceSame j] at chosen
      exact terminal j apart inside (by simp [chosen])
    rw [card_halfSixGroupReverseSurvivalPhases_eq_max_of_aligned_ends rows tuned group i x h s
      ⟨0,pos⟩ aligned, maximum tuned sourceSame]
  refine ⟨tuned, sourceSame, unusedSame, attains, ?_⟩
  intro other same
  rw [attains, ← maximum other same]
  exact halfSixGroupMaximumReverseSurvival_le_card rows other group i x h s

end OnlineReachabilityPreservers
