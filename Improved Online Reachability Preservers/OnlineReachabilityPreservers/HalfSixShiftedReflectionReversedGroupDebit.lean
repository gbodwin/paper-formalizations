import OnlineReachabilityPreservers.HalfSixShiftedReflectionReversedBlocks
import OnlineReachabilityPreservers.HalfSixShiftedReflectionGroupedAsymmetricBands

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

/-- With opposite signs, the charge of equal-gap comparisons depends
on the reflected sum, irrespective of which row has positive sign. -/
theorem signedOppositeCrossing_count_of_equal_gap_of_ne {r L a b c d : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i j : Fin r)
    (positive : 0 < L) (forward : a ≤ b) (reverse : c ≤ d)
    (gap : b - a = d - c) (opposite : sign i ≠ sign j) :
    let width := min L (b - a)
    let residue := L - 1 - ((a + (origin i).val) + (d + (origin j).val)) % L
    (univ.filter fun s : Fin L =>
      let phase := shiftedSignedCommonHalfSixPhase origin sign s
      (a + (phase i).val) / L ≠ (b + (phase i).val) / L ∧
      (c + (phase j).val) / L = (d + (phase j).val) / L).card =
      min (min width (L - width)) (min residue (L - residue)) := by
  by_cases first : sign i = true
  · have second : sign j = false := by simpa [first] using opposite
    exact signedOppositeCrossing_count_of_equal_gap_of_pos_neg origin sign i j positive
      forward reverse gap first second
  · have neg : sign i = false := by simpa using first
    have pos : sign j = true := by simpa [neg] using opposite
    rw [signedOppositeCrossing_count_comm_of_equal_gap origin sign i j positive forward reverse gap,
      signedOppositeCrossing_count_of_equal_gap_of_pos_neg origin sign j i positive reverse forward gap.symm pos neg]
    have reflected : (c + (origin j).val) + (b + (origin i).val) =
        (a + (origin i).val) + (d + (origin j).val) := by omega
    simp only [reflected, ← gap]

/-- The long-block closed charge holds in either sign orientation. -/
theorem two_mul_signedOppositeCrossing_sum_reversed_blocks_of_ne {r L : ℕ}
    (origin : Fin r → Fin L) (sign : Fin r → Bool) (i j : Fin r)
    (positive : 0 < L) (opposite : sign i ≠ sign j)
    (m baseI baseJ : ℕ) (long : L ≤ m) :
    let residue := L - 1 - ((baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val)) % L
    let d := min residue (L-residue)
    2 * (∑ pair ∈ ((range m).product (range m)).filter (fun p => p.1 < p.2),
      (univ.filter fun s : Fin L =>
        let phase := shiftedSignedCommonHalfSixPhase origin sign s
        (baseI + pair.1 + (phase i).val) / L ≠ (baseI + pair.2 + (phase i).val) / L ∧
        (baseJ + (m - 1 - pair.2) + (phase j).val) / L =
          (baseJ + (m - 1 - pair.1) + (phase j).val) / L).card) =
      (2*m-L)*(d*(L-d)) := by
  let normalized (k : Fin r) := decide (k = i)
  have apart : i ≠ j := fun same => opposite (congrArg sign same)
  have pos : normalized i = true := by simp [normalized]
  have neg : normalized j = false := by simp [normalized,Ne.symm apart]
  let support := ((range m).product (range m)).filter (fun p => p.1 < p.2)
  let charge (pattern : Fin r → Bool) (pair : ℕ × ℕ) :=
    (univ.filter fun s : Fin L =>
      let phase := shiftedSignedCommonHalfSixPhase origin pattern s
      (baseI + pair.1 + (phase i).val) / L ≠ (baseI + pair.2 + (phase i).val) / L ∧
      (baseJ + (m - 1 - pair.2) + (phase j).val) / L =
        (baseJ + (m - 1 - pair.1) + (phase j).val) / L).card
  have sameCharge : (∑ pair ∈ support, charge sign pair) = ∑ pair ∈ support, charge normalized pair := by
    apply sum_congr rfl
    rintro ⟨a,b⟩ on
    obtain ⟨bounds, earlier⟩ := mem_filter.mp on
    obtain ⟨aLt,bLt⟩ := mem_product.mp bounds
    rw [mem_range] at aLt bLt
    have ab : a < b := earlier
    have forward : baseI + a ≤ baseI + b := by omega
    have reverse : baseJ + (m - 1 - b) ≤ baseJ + (m - 1 - a) := by omega
    have equal : baseI + b - (baseI + a) = baseJ + (m - 1 - a) - (baseJ + (m - 1 - b)) := by omega
    change charge sign (a,b) = charge normalized (a,b)
    exact (signedOppositeCrossing_count_of_equal_gap_of_ne origin sign i j positive forward reverse equal opposite).trans
      (signedOppositeCrossing_count_of_equal_gap_of_pos_neg origin normalized i j positive forward reverse equal pos neg).symm
  change 2 * (∑ pair ∈ support, charge sign pair) = _
  rw [sameCharge]
  exact two_mul_signedOppositeCrossing_sum_reversed_blocks_of_pos_neg origin normalized i j positive pos neg
    m baseI baseJ long

/-- A consecutive reversed block in actual rows contributes its raw phase
charge to the reflected threshold group of its source row. -/
theorem halfSixReflectedGroup_pays_of_reversed_block {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool)
    (i j : Fin r) (positive : 0 < L) (opposite : sign i ≠ sign j)
    (m baseI baseJ : ℕ) (long : L ≤ m) (label : ℕ → Fin n)
    (first : ∀ a < m, label a ∈ rows i ∧ (rows i).idxOf (label a) = baseI + a)
    (second : ∀ a < m, label a ∈ rows j ∧ (rows j).idxOf (label a) = baseJ + (m - 1 - a)) :
    let x := L - 1 - ((baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val)) % L
    let d := min x (L-x)
    2 * (rows i).length ≤ (2*m-L)*(L-d) →
    (rows i).length * d ≤
      ∑ z ∈ (halfSixSignedOppositeCases rows).filter
        (fun z => z.1 = i ∧ halfSixReflectedCaseThreshold rows origin z = x),
          halfSixSignedOppositePairDebitOn rows origin sign {z} := by
  intro x d allowance
  let support := ((range m).product (range m)).filter (fun p => p.1 < p.2)
  let toCase (p : ℕ × ℕ) := (i,j,label p.1,label p.2)
  let group := (halfSixSignedOppositeCases rows).filter
    (fun z => z.1 = i ∧ halfSixReflectedCaseThreshold rows origin z = x)
  let weight (z : Fin r × Fin r × Fin n × Fin n) := halfSixSignedOppositePairDebitOn rows origin sign {z}
  let phases (p : ℕ × ℕ) := (univ.filter fun s : Fin L =>
    let phase := shiftedSignedCommonHalfSixPhase origin sign s
    (baseI + p.1 + (phase i).val) / L ≠ (baseI + p.2 + (phase i).val) / L ∧
    (baseJ + (m - 1 - p.2) + (phase j).val) / L =
      (baseJ + (m - 1 - p.1) + (phase j).val) / L).card
  have sourceBound (p : ℕ × ℕ) (on : p ∈ support) : p.1 < m ∧ p.2 < m ∧ p.1 < p.2 := by
    obtain ⟨bounds, order⟩ := mem_filter.mp on
    obtain ⟨a,b⟩ := mem_product.mp bounds
    exact ⟨mem_range.mp a,mem_range.mp b,order⟩
  have inGroup : support.image toCase ⊆ group := by
    intro z atImage
    obtain ⟨⟨a,b⟩,pairOn,rfl⟩ := mem_image.mp atImage
    obtain ⟨aLt,bLt,ab⟩ := sourceBound (a,b) pairOn
    have iNej : i ≠ j := fun eq => opposite (congrArg sign eq)
    obtain ⟨aI,rankAI⟩ := first a aLt
    obtain ⟨bI,rankBI⟩ := first b bLt
    obtain ⟨aJ,rankAJ⟩ := second a aLt
    obtain ⟨bJ,rankBJ⟩ := second b bLt
    apply mem_filter.mpr
    refine ⟨?_,rfl,?_⟩
    · simp only [toCase, halfSixSignedOppositeCases, mem_filter, mem_univ, true_and]
      exact ⟨iNej,⟨aI,bI,by omega⟩,⟨bJ,aJ,by omega⟩⟩
    · change L-1-(((rows i).idxOf (label a) + (origin i).val) +
        ((rows j).idxOf (label a) + (origin j).val)) % L = x
      rw [rankAI,rankAJ]
      have reflected : (baseI+a + (origin i).val) + (baseJ+(m-1-a) + (origin j).val) =
          (baseI+m-1 + (origin i).val) + (baseJ + (origin j).val) := by omega
      rw [reflected]
  have injective : Set.InjOn toCase ↑support := by
    intro p pOn q qOn same
    obtain ⟨p₁,p₂,_⟩ := sourceBound p pOn
    obtain ⟨q₁,q₂,_⟩ := sourceBound q qOn
    have firstLabel : label p.1 = label q.1 := congrArg (fun z => z.2.2.1) same
    have secondLabel : label p.2 = label q.2 := congrArg (fun z => z.2.2.2) same
    apply Prod.ext
    · have rank := congrArg (fun v => (rows i).idxOf v) firstLabel
      rw [(first _ p₁).2,(first _ q₁).2] at rank
      omega
    · have rank := congrArg (fun v => (rows i).idxOf v) secondLabel
      rw [(first _ p₂).2,(first _ q₂).2] at rank
      omega
  have chargeEq (p : ℕ × ℕ) (on : p ∈ support) : phases p = weight (toCase p) := by
    obtain ⟨aLt,bLt,ordered⟩ := sourceBound p on
    have forward : baseI + p.1 ≤ baseI + p.2 := by omega
    have reverse : baseJ + (m - 1 - p.2) ≤ baseJ + (m - 1 - p.1) := by omega
    simpa only [phases, weight, toCase, halfSixSignedOppositePairDebitOn, sum_singleton,
      (first _ aLt).2,(first _ bLt).2,(second _ aLt).2,(second _ bLt).2] using
        signedOppositeCrossing_count origin sign i j positive forward reverse
  have enough : (rows i).length * d ≤ ∑ p ∈ support, phases p := by
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    have doubled := two_mul_signedOppositeCrossing_sum_reversed_blocks_of_ne origin sign i j positive opposite
      m baseI baseJ long
    change 2 * (∑ p ∈ support, phases p) = (2*m-L)*(d*(L-d)) at doubled
    rw [doubled]
    calc
      _ = (2 * (rows i).length) * d := by ring
      _ ≤ ((2*m-L)*(L-d))*d := Nat.mul_le_mul_right d allowance
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ support, phases p := enough
    _ = ∑ p ∈ support, weight (toCase p) := sum_congr rfl chargeEq
    _ = ∑ z ∈ support.image toCase, weight z := (sum_image injective).symm
    _ ≤ ∑ z ∈ group, weight z := sum_le_sum_of_subset inGroup

/-- If every realized reflected threshold contains a sufficiently long
reversed rank block, every comparison can be covered by a band at the
exact minimum mixed cost. -/
theorem halfSix_exists_fullAsymmetricBand_attaining_minimum_of_reversed_blocks {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (origin : Fin r → Fin L) (sign : Fin r → Bool) (span : ℕ)
    (positive : 0 < L)
    (geometry : ∀ i j x y, (i,j,x,y) ∈ halfSixSignedOppositeCases rows →
      sign i ≠ sign j ∧ (rows i).idxOf y - (rows i).idxOf x = (rows j).idxOf x - (rows j).idxOf y)
    (blocks : ∀ i x, x ∈ ((halfSixSignedOppositeCases rows).filter (fun z => z.1 = i)).image
        (halfSixReflectedCaseThreshold rows origin) →
      ∃ (j : Fin r) (m baseI baseJ : ℕ) (label : ℕ → Fin n),
        sign i ≠ sign j ∧ L ≤ m ∧
        (∀ a < m, label a ∈ rows i ∧ (rows i).idxOf (label a) = baseI + a) ∧
        (∀ a < m, label a ∈ rows j ∧ (rows j).idxOf (label a) = baseJ + (m-1-a)) ∧
        x = L-1-((baseI + m - 1 + (origin i).val) + (baseJ + (origin j).val)) % L ∧
        2*(rows i).length ≤ (2*m-L)*(L-min x (L-x))) :
    ∃ head tail : Fin r → ℕ,
      (∀ z ∈ halfSixSignedOppositeCases rows,
        halfSixOppositeCaseFitsAsymmetricBand rows origin sign head tail z) ∧
      halfSixAsymmetricBandRepairDebit rows origin sign head tail span (fun _ => True) =
        halfSixMinimumAsymmetricBandRepairDebit rows origin sign span := by
  apply halfSix_exists_fullAsymmetricBand_attaining_minimum_of_equal_gaps rows origin sign span positive geometry
  intro i x selected
  obtain ⟨j,m,baseI,baseJ,label,opp,long,baseRanks,reverseRanks,threshold,pays⟩ := blocks i x selected
  rw [threshold] at pays ⊢
  exact halfSixReflectedGroup_pays_of_reversed_block rows origin sign i j positive opp
    m baseI baseJ long label baseRanks reverseRanks pays

end OnlineReachabilityPreservers
