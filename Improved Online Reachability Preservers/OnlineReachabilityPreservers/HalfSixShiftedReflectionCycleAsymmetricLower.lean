import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricCycleObstruction
import OnlineReachabilityPreservers.HalfSixShiftedReflectionCycleAsymmetric

namespace OnlineReachabilityPreservers.PaddedReflectionCycle

open Finset
open scoped BigOperators Classical

/-- Tail threshold shared by the equal-gap, opposite-sign comparisons
on a block of the padded cycle. -/
def cycleTailResidue (o : Fin 4 → Fin 10) (e : Fin 4) : ℕ :=
  (10 - cycleResidue o e) % 10

private theorem cycleTailResidue_lt (o : Fin 4 → Fin 10) (e : Fin 4) :
    cycleTailResidue o e < 10 :=
  Nat.mod_lt _ (by decide)

private theorem cycleTailResidue_eq_rankSum (o : Fin 4 → Fin 10) (e : Fin 4) :
    cycleTailResidue o e =
      9 - ((cycleBases e).1 + (cycleBases e).2 + 15 +
        (o (cycleEdges e).1).val + (o (cycleEdges e).2).val) % 10 := by
  unfold cycleTailResidue cycleResidue
  omega

private theorem negCycleTailResidue_modEq (m : ℕ) :
    ((10 - m % 10) % 10 : ℕ) ≡ -(m : ℤ) [ZMOD 10] := by
  have first : ((10 - m % 10) % 10 : ℕ) ≡ ((10 - m % 10 : ℕ) : ℤ) [ZMOD 10] := by
    apply Int.natCast_modEq_iff.mpr
    exact Nat.mod_modEq _ _
  refine first.trans ?_
  have small := Nat.mod_lt m (by decide : 0 < 10)
  have repr : ((10 - m % 10 : ℕ) : ℤ) = 10 - (m % 10 : ℕ) := by omega
  rw [repr, ← zero_sub (m : ℤ)]
  have ten : (10 : ℤ) ≡ 0 [ZMOD 10] := by decide
  have rem : (m % 10 : ℕ) ≡ (m : ℤ) [ZMOD 10] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  exact ten.sub rem

private theorem cycleTailResidue_alternating_sum (o : Fin 4 → Fin 10) :
    (5 : ℤ) ≡ (cycleTailResidue o 0 : ℤ) - cycleTailResidue o 1 +
      ((cycleTailResidue o 3 : ℤ) - cycleTailResidue o 2) [ZMOD 10] := by
  have r0 : (cycleTailResidue o 0 : ℤ) ≡ -((16 + (o 0).val + (o 1).val : ℕ) : ℤ) [ZMOD 10] :=
    negCycleTailResidue_modEq _
  have r1 : (cycleTailResidue o 1 : ℤ) ≡ -((32 + (o 0).val + (o 3).val : ℕ) : ℤ) [ZMOD 10] :=
    negCycleTailResidue_modEq _
  have r2 : (cycleTailResidue o 2 : ℤ) ≡ -((32 + (o 1).val + (o 2).val : ℕ) : ℤ) [ZMOD 10] :=
    negCycleTailResidue_modEq _
  have r3 : (cycleTailResidue o 3 : ℤ) ≡ -((53 + (o 2).val + (o 3).val : ℕ) : ℤ) [ZMOD 10] :=
    negCycleTailResidue_modEq _
  have sum := (r0.sub r1).add (r3.sub r2)
  have defect : -((16 + (o 0).val + (o 1).val : ℕ) : ℤ) - -((32 + (o 0).val + (o 3).val : ℕ) : ℤ) +
      (-((53 + (o 2).val + (o 3).val : ℕ) : ℤ) - -((32 + (o 1).val + (o 2).val : ℕ) : ℤ)) = -5 := by
    omega
  rw [defect] at sum
  exact (show (5 : ℤ) ≡ -5 [ZMOD 10] by decide).trans sum.symm

private theorem cycleLabel_rank_sum (e : Fin 4) (a : Fin 16) :
    (paddedCycleRows (cycleEdges e).1).idxOf (cycleLabel e a) +
      (paddedCycleRows (cycleEdges e).2).idxOf (cycleLabel e a) =
      (cycleBases e).1 + (cycleBases e).2 + 15 := by
  obtain ⟨_,_,left,right⟩ := cycleLabel_indices e a
  rw [left,right]
  have small := a.isLt
  omega

private theorem cycleLabel_forward_fits_iff (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (head tail : Fin 4 → ℕ) (e : Fin 4) (a b : Fin 16) (ordered : a < b)
    (different : s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    let i := (cycleEdges e).1
    let j := (cycleEdges e).2
    halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s head tail (i,j,cycleLabel e a,cycleLabel e b) ↔
      cycleTailResidue o e ≤ tail i ∨ 10-cycleTailResidue o e ≤ head i := by
  let i := (cycleEdges e).1
  let j := (cycleEdges e).2
  obtain ⟨_,_,leftA,rightA⟩ := cycleLabel_indices e a
  obtain ⟨_,_,leftB,rightB⟩ := cycleLabel_indices e b
  have forward : (paddedCycleRows i).idxOf (cycleLabel e a) ≤ (paddedCycleRows i).idxOf (cycleLabel e b) := by
    simpa only [i,leftA,leftB] using Nat.add_le_add_left (show a.val ≤ b.val from ordered.le) (cycleBases e).1
  have reverse : (paddedCycleRows j).idxOf (cycleLabel e b) ≤ (paddedCycleRows j).idxOf (cycleLabel e a) := by
    rw [rightB,rightA]
    exact Nat.add_le_add_left (Nat.sub_le_sub_left ordered.le 15) _
  have equalGap :
      (paddedCycleRows i).idxOf (cycleLabel e b) - (paddedCycleRows i).idxOf (cycleLabel e a) =
      (paddedCycleRows j).idxOf (cycleLabel e a) - (paddedCycleRows j).idxOf (cycleLabel e b) := by
    rw [leftA,leftB,rightA,rightB]
    have aLt := a.isLt
    have bLt := b.isLt
    omega
  have residue : 9 - (((paddedCycleRows i).idxOf (cycleLabel e a) + (o i).val) +
      ((paddedCycleRows j).idxOf (cycleLabel e a) + (o j).val)) % 10 = cycleTailResidue o e := by
    have sums := cycleLabel_rank_sum e a
    rw [cycleTailResidue_eq_rankSum]
    congr 2
    dsimp only [i,j]
    omega
  simpa only [residue] using
    halfSixOppositeCaseFitsAsymmetricBand_iff_of_equal_gap paddedCycleRows o s head tail
      i j (cycleLabel e a) (cycleLabel e b) (by decide) different forward reverse equalGap

private theorem cycleLabel_backward_fits_iff (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (head tail : Fin 4 → ℕ) (e : Fin 4) (a b : Fin 16) (ordered : a < b)
    (different : s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    let i := (cycleEdges e).1
    let j := (cycleEdges e).2
    halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s head tail (j,i,cycleLabel e b,cycleLabel e a) ↔
      cycleTailResidue o e ≤ tail j ∨ 10-cycleTailResidue o e ≤ head j := by
  let i := (cycleEdges e).1
  let j := (cycleEdges e).2
  obtain ⟨_,_,leftA,rightA⟩ := cycleLabel_indices e a
  obtain ⟨_,_,leftB,rightB⟩ := cycleLabel_indices e b
  have forward : (paddedCycleRows j).idxOf (cycleLabel e b) ≤ (paddedCycleRows j).idxOf (cycleLabel e a) := by
    rw [rightB,rightA]
    exact Nat.add_le_add_left (Nat.sub_le_sub_left ordered.le 15) _
  have reverse : (paddedCycleRows i).idxOf (cycleLabel e a) ≤ (paddedCycleRows i).idxOf (cycleLabel e b) := by
    simpa only [i,leftA,leftB] using Nat.add_le_add_left (show a.val ≤ b.val from ordered.le) (cycleBases e).1
  have equalGap :
      (paddedCycleRows j).idxOf (cycleLabel e a) - (paddedCycleRows j).idxOf (cycleLabel e b) =
      (paddedCycleRows i).idxOf (cycleLabel e b) - (paddedCycleRows i).idxOf (cycleLabel e a) := by
    rw [leftA,leftB,rightA,rightB]
    have aLt := a.isLt
    have bLt := b.isLt
    omega
  have residue : 9 - (((paddedCycleRows j).idxOf (cycleLabel e b) + (o j).val) +
      ((paddedCycleRows i).idxOf (cycleLabel e b) + (o i).val)) % 10 = cycleTailResidue o e := by
    have sums := cycleLabel_rank_sum e b
    rw [cycleTailResidue_eq_rankSum]
    congr 2
    dsimp only [i,j]
    omega
  simpa only [residue] using
    halfSixOppositeCaseFitsAsymmetricBand_iff_of_equal_gap paddedCycleRows o s head tail
      j i (cycleLabel e b) (cycleLabel e a) (by decide) different.symm forward reverse equalGap

set_option maxRecDepth 8192 in
private theorem cycleRepresentative_cases (e : Fin 4) (a b : Fin 16) (ordered : a < b) :
    let i := (cycleEdges e).1
    let j := (cycleEdges e).2
    let x := cycleLabel e a
    let y := cycleLabel e b
    (i,j,x,y) ∈ halfSixSignedOppositeCases paddedCycleRows ∧
      (j,i,y,x) ∈ halfSixSignedOppositeCases paddedCycleRows := by
  let i := (cycleEdges e).1
  let j := (cycleEdges e).2
  let x := cycleLabel e a
  let y := cycleLabel e b
  obtain ⟨ha,hj,ea,ej⟩ := cycleLabel_indices e a
  obtain ⟨hb,hk,eb,ek⟩ := cycleLabel_indices e b
  have apart : ∀ e : Fin 4, (cycleEdges e).1 ≠ (cycleEdges e).2 := by decide +kernel
  have first : SourceAudit.BeforeIn paddedCycleRows i x y := ⟨ha,hb,by rw [ea,eb]; omega⟩
  have second : SourceAudit.BeforeIn paddedCycleRows j y x := ⟨hk,hj,by
    rw [ek,ej]
    have haLt := a.isLt
    have hbLt := b.isLt
    omega⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _, apart e, first, second⟩,
    mem_filter.mpr ⟨mem_univ _, (apart e).symm, second, first⟩⟩

set_option maxRecDepth 8192 in
/-- In an alternating origin/sign profile, admitting every opposite
case is equivalent to fitting the tail residue at both rows of each
shared block. -/
theorem paddedCycle_allAsymmetricFits_iff (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (head tail : Fin 4 → ℕ)
    (opposite : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    (∀ z ∈ halfSixSignedOppositeCases paddedCycleRows,
      halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s head tail z) ↔
    ∀ e, (cycleTailResidue o e ≤ tail (cycleEdges e).1 ∨ 10-cycleTailResidue o e ≤ head (cycleEdges e).1) ∧
      (cycleTailResidue o e ≤ tail (cycleEdges e).2 ∨ 10-cycleTailResidue o e ≤ head (cycleEdges e).2) := by
  constructor
  · intro fits e
    have on := cycleRepresentative_cases e 0 1 (by decide)
    exact ⟨(cycleLabel_forward_fits_iff o s head tail e 0 1 (by decide) (opposite e)).mp (fits _ on.1),
      (cycleLabel_backward_fits_iff o s head tail e 0 1 (by decide) (opposite e)).mp (fits _ on.2)⟩
  · intro residue
    apply paddedCycleOppositeCases_induction
    · intro e a b order
      exact (cycleLabel_forward_fits_iff o s head tail e a b order (opposite e)).mpr (residue e).1
    · intro e a b order
      exact (cycleLabel_backward_fits_iff o s head tail e a b order (opposite e)).mpr (residue e).2

/-- The width-ten cycle has a displacement of five. Any bands
covering all its blocks under alternating signs must spend at least
ten units of head and tail width across the four rows. -/
theorem paddedCycle_allAsymmetricFits_width_lower (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (head tail : Fin 4 → ℕ) (opposite : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2)
    (fits : ∀ z ∈ halfSixSignedOppositeCases paddedCycleRows,
      halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s head tail z) :
    10 ≤ ∑ i, (head i + tail i) := by
  have residue := (paddedCycle_allAsymmetricFits_iff o s head tail opposite).mp fits
  have bound := asymmetricFourCycleBands_cyclicDistance_le
    ⟨cycleTailResidue_lt o 0, cycleTailResidue_lt o 1, cycleTailResidue_lt o 2, cycleTailResidue_lt o 3⟩
    (residue 0).1 (residue 1).1 (residue 0).2 (residue 2).1
    (residue 2).2 (residue 3).1 (residue 1).2 (residue 3).2 (cycleTailResidue_alternating_sum o)
  rw [Fin.sum_univ_four]
  change (10 : ℕ) ≤ head 0 + tail 0 + (head 1 + tail 1) + (head 2 + tail 2) + (head 3 + tail 3) at bound
  omega

set_option maxRecDepth 8192 in
private theorem paddedCycle_asymmetricBand_all_sources (i : Fin 4) :
    i ∈ halfSixSourceRowsForBand paddedCycleRows (fun _ => True) := by
  have first := cycleRepresentative_cases 0 0 1 (by decide)
  have last := cycleRepresentative_cases 3 0 1 (by decide)
  simp only [halfSixSourceRowsForBand, mem_image, mem_filter, and_true]
  fin_cases i
  · exact ⟨_, first.1, rfl⟩
  · exact ⟨_, first.2, rfl⟩
  · exact ⟨_, last.1, rfl⟩
  · exact ⟨_, last.2, rfl⟩

private theorem paddedCycleAsymmetricBandDebit_all_eq (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (head tail : Fin 4 → ℕ) :
    halfSixAsymmetricBandRepairDebit paddedCycleRows o s head tail 0 (fun _ => True) =
      ∑ i, min 10 (head i + tail i) * (paddedCycleRows i).length := by
  have outside : halfSixOppositeCasesOutside paddedCycleRows (fun _ => True) = ∅ := by
    ext a
    simp [halfSixOppositeCasesOutside]
  unfold halfSixAsymmetricBandRepairDebit
  rw [paddedCycleRows_longCornerDebit, outside]
  simp only [Nat.min_zero, Nat.zero_min, Nat.zero_mul, Nat.zero_div, Nat.mul_zero, Nat.add_zero,
    sum_const_zero, Nat.zero_add, halfSixSignedOppositePairDebitOn, sum_empty,
    halfSixRowsForBand, paddedCycle_asymmetricBand_all_sources, ite_true]

/-- Even with independent origins and widths, an alternating-sign
full band cover of the padded cycle costs at least 320. -/
theorem paddedCycle_allAsymmetricBandDebit_lower (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (head tail : Fin 4 → ℕ) (opposite : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2)
    (fits : ∀ z ∈ halfSixSignedOppositeCases paddedCycleRows,
      halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s head tail z) :
    320 ≤ halfSixAsymmetricBandRepairDebit paddedCycleRows o s head tail 0 (fun _ => True) := by
  rw [paddedCycleAsymmetricBandDebit_all_eq]
  have lower : ∀ i, 32 ≤ (paddedCycleRows i).length := by decide +kernel
  by_cases capped : ∀ i, head i + tail i ≤ 10
  · calc
      320 ≤ (∑ i, (head i + tail i)) * 32 :=
        Nat.mul_le_mul_right 32 (paddedCycle_allAsymmetricFits_width_lower o s head tail opposite fits)
      _ ≤ _ := by
        rw [sum_mul]
        exact sum_le_sum (fun i _ => by
          rw [min_eq_right (capped i)]
          exact Nat.mul_le_mul_left _ (lower i))
  · push Not at capped
    obtain ⟨i,big⟩ := capped
    refine (show 320 ≤ min 10 (head i + tail i) * (paddedCycleRows i).length by
      rw [min_eq_left big.le]
      exact Nat.mul_le_mul_left 10 (lower i)).trans ?_
    exact single_le_sum
      (f := fun i => min 10 (head i + tail i) * (paddedCycleRows i).length)
      (fun _ _ => Nat.zero_le _) (mem_univ i)


/-- Origins and independent widths attaining the full-cover lower
bound on the alternating padded cycle. -/
theorem paddedCycle_allAsymmetricBandDebit_attained :
    ∃ (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (head tail : Fin 4 → ℕ),
      (∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) ∧
      (∀ z ∈ halfSixSignedOppositeCases paddedCycleRows,
        halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s head tail z) ∧
      halfSixAsymmetricBandRepairDebit paddedCycleRows o s head tail 0 (fun _ => True) = 320 := by
  let o : Fin 4 → Fin 10 := ![0,0,9,8]
  let s : Fin 4 → Bool := ![true,false,true,false]
  let head : Fin 4 → ℕ := ![0,1,1,0]
  let tail : Fin 4 → ℕ := ![4,4,0,0]
  have alternating : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2 := by
    dsimp only [s]
    decide +kernel
  refine ⟨o,s,head,tail,alternating,?_,?_⟩
  · apply (paddedCycle_allAsymmetricFits_iff o s head tail alternating).mpr
    dsimp only [o,head,tail]
    decide +kernel
  · rw [paddedCycleAsymmetricBandDebit_all_eq]
    dsimp only [head,tail]
    decide +kernel

end OnlineReachabilityPreservers.PaddedReflectionCycle
