import Mathlib.Order.Interval.Finset.Nat
import OnlineReachabilityPreservers.HalfSixShiftedContiguousCleaning

/-! Choose shifted half-six cut phases by averaging their crossing costs. -/

namespace OnlineReachabilityPreservers

open Finset

private theorem phasedComparison_crosses_iff {a b L offset : ℕ} (positive : 0 < L)
    (ordered : a ≤ b) :
    (a+offset)/L ≠ (b+offset)/L ↔ L-min L (b-a) ≤ (a+offset)%L := by
  have endpoint : b+offset = a+offset+(b-a) := by omega
  rw [endpoint, Nat.add_div (a := a+offset) (b := b-a) positive]
  by_cases long : L ≤ b-a
  · rw [min_eq_left long]
    have div : 1 ≤ (b-a)/L := (Nat.le_div_iff_mul_le positive).mpr (by simpa using long)
    split_ifs <;> omega
  · have short : b-a < L := Nat.lt_of_not_ge long
    rw [min_eq_right short.le, Nat.div_eq_of_lt short, Nat.mod_eq_of_lt short]
    split_ifs <;> omega

/-- A rank pair crosses a block boundary for exactly its rank difference,
clipped at the block width, of the possible offsets. -/
theorem phasedComparison_crossing_count {a b L : ℕ} (positive : 0 < L) (ordered : a ≤ b) :
    (univ.filter fun offset : Fin L => (a+offset.val)/L ≠ (b+offset.val)/L).card = min L (b-a) := by
  let d := min L (b-a)
  let limit := L-d
  have dFit : d ≤ L := min_le_left _ _
  have band {offset : Fin L} (h : offset ∈ univ.filter fun offset : Fin L =>
      (a+offset.val)/L ≠ (b+offset.val)/L) : limit ≤ (a+offset.val)%L :=
    (phasedComparison_crosses_iff positive ordered).mp (mem_filter.mp h).2
  change _ = d
  rw [← card_range d]
  apply card_bij (fun offset _ => (a+offset.val)%L-limit)
  · intro offset h
    have lo := band h
    have hi := Nat.mod_lt (a+offset.val) positive
    apply mem_range.mpr
    dsimp only [limit] at lo ⊢
    omega
  · intro x hx y hy equal
    have loX := band hx
    have loY := band hy
    have rs : (a+x.val)%L = (a+y.val)%L := by omega
    have cancel := Nat.ModEq.add_left_cancel' a rs
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using cancel)
  · intro k hk
    have small := mem_range.mp hk
    let target := limit+k
    have fits : target < L := by dsimp only [target, limit]; omega
    let u := target+L-a%L
    let offset : Fin L := ⟨u%L, Nat.mod_lt u positive⟩
    have le := (Nat.mod_lt a positive).le
    have sum : a%L+u = target+L := by dsimp only [u]; omega
    have rem : (a+offset.val)%L = target := calc
      _ = (a%L+u)%L := by simp [offset, Nat.add_mod_mod]
      _ = (target+L)%L := by rw [sum]
      _ = target := by simp [Nat.mod_eq_of_lt fits]
    refine ⟨offset,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · apply (phasedComparison_crosses_iff positive ordered).mpr
      rw [rem]
      exact Nat.le_add_right _ _
    · rw [rem]
      simp [target]

/-- Compute the number of common phases that cut the first comparison
while leaving the second comparison intact. -/
def commonPhaseCrossingOnlyCount (L a b c d : ℕ) : ℕ :=
  let A := L-min L (b-a)
  let U := L-min L (d-c)
  let shift := (c%L+L-a%L)%L
  (U-shift-A)+(min L (L+U-shift)-max A (L-shift))

/-- The residues at the first start for which only its comparison
crosses. The two intervals lie on opposite sides of the wrap. -/
def commonPhaseCrossingOnlyResidues (L a b c d : ℕ) : Finset ℕ :=
  let A := L-min L (b-a)
  let U := L-min L (d-c)
  let shift := (c%L+L-a%L)%L
  Ico A (U-shift) ∪ Ico (max A (L-shift)) (min L (L+U-shift))

theorem commonPhaseCrossingOnlyResidues_lt {L a b c d x : ℕ}
    (on : x ∈ commonPhaseCrossingOnlyResidues L a b c d) : x < L := by
  simp only [commonPhaseCrossingOnlyResidues,mem_union,mem_Ico,lt_min_iff] at on
  have upper : L-min L (d-c) ≤ L := Nat.sub_le _ _
  omega

theorem phasedComparison_crosses_iff_mem_residues {a b L : ℕ}
    (positive : 0 < L) (ordered : a ≤ b) (s : Fin L) :
    (a+s.val)/L ≠ (b+s.val)/L ↔ (a+s.val)%L ∈ Ico (L-min L (b-a)) L := by
  rw [mem_Ico,phasedComparison_crosses_iff positive ordered]
  exact (and_iff_left (Nat.mod_lt _ positive)).symm

theorem phasedComparison_crossing_only_iff_mem_residues {a b c d L : ℕ}
    (positive : 0 < L) (first : a ≤ b) (second : c ≤ d) (s : Fin L) :
    ((a+s.val)/L ≠ (b+s.val)/L ∧ (c+s.val)/L = (d+s.val)/L) ↔
      (a+s.val)%L ∈ commonPhaseCrossingOnlyResidues L a b c d := by
  let A := L-min L (b-a)
  let U := L-min L (d-c)
  let s₀ := c%L+L-a%L
  let shift := s₀%L
  let left := Ico A (U-shift)
  let right := Ico (max A (L-shift)) (min L (L+U-shift))
  have shiftSmall : shift < L := Nat.mod_lt _ positive
  have Ule : U ≤ L := Nat.sub_le _ _
  have shiftRank (s : Fin L) : ((a+s.val)%L+shift)%L = (c+s.val)%L := by
    have sum : a%L+s₀ = c%L+L := by
      dsimp [s₀]
      have := Nat.mod_lt a positive
      omega
    calc
      _ = ((a%L+s₀)+s.val)%L := by
        dsimp [shift]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]
        rw [Nat.add_right_comm, Nat.add_assoc, Nat.add_assoc, Nat.mod_add_mod]
      _ = _ := by rw [sum,Nat.add_right_comm,Nat.add_mod_right,Nat.mod_add_mod]
  have beforeAfter {x : ℕ} (small : x < L) :
      A ≤ x ∧ (x+shift)%L < U ↔ x ∈ left ∪ right := by
    simp only [left,right,mem_union,mem_Ico,max_le_iff,lt_min_iff]
    by_cases wrap : L ≤ x+shift
    · rw [Nat.mod_eq_sub_mod wrap,Nat.mod_eq_of_lt (show x+shift-L < L by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge wrap)]
      omega
  change _ ↔ (a+s.val)%L ∈ left ∪ right
  rw [← beforeAfter (Nat.mod_lt _ positive), shiftRank]
  rw [phasedComparison_crosses_iff positive first]
  change (A ≤ (a+s.val)%L ∧ _) ↔ (A ≤ (a+s.val)%L ∧ _)
  apply and_congr_right
  intro _
  rw [← not_ne_iff, phasedComparison_crosses_iff positive second]
  exact not_le

/-- Adding a fixed start permutes the phases modulo the positive width. -/
theorem card_common_phases_with_residue_in {L : ℕ} (a : ℕ) (positive : 0 < L)
    (allowed : Finset ℕ) (bounds : ∀ x ∈ allowed, x < L) :
    (univ.filter fun s : Fin L => (a+s.val)%L ∈ allowed).card = allowed.card := by
  apply card_bij (fun s _ => (a+s.val)%L)
  · intro s on
    exact (mem_filter.mp on).2
  · intro s _ t _ equal
    have cancel := Nat.ModEq.add_left_cancel' a equal
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] using cancel)
  · intro x on
    let y := x+L-a%L
    let s : Fin L := ⟨y%L,Nat.mod_lt _ positive⟩
    have sum : a%L+y = x+L := by
      dsimp [y]
      have := Nat.mod_lt a positive
      omega
    have rem : (a+s.val)%L = x := calc
      _ = (a%L+y)%L := by simp [s,Nat.add_mod_mod]
      _ = (x+L)%L := by rw [sum]
      _ = x := by simp [Nat.mod_eq_of_lt (bounds x on)]
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,rem ▸ on⟩,rem⟩

/-- The exact common-phase crossing count for arbitrary starting rank
residues. The two terms count the residues before and after wraparound
when translating the first start to the second. -/
theorem phasedComparison_crossing_only_count {a b c d L : ℕ}
    (positive : 0 < L) (first : a ≤ b) (second : c ≤ d) :
    (univ.filter fun s : Fin L =>
      (a+s.val)/L ≠ (b+s.val)/L ∧ (c+s.val)/L = (d+s.val)/L).card =
      commonPhaseCrossingOnlyCount L a b c d := by
  classical
  let A := L-min L (b-a)
  let U := L-min L (d-c)
  let shift := (c%L+L-a%L)%L
  let left := Ico A (U-shift)
  let right := Ico (max A (L-shift)) (min L (L+U-shift))
  have count :
      (univ.filter fun s : Fin L =>
        (a+s.val)/L ≠ (b+s.val)/L ∧ (c+s.val)/L = (d+s.val)/L).card =
        (left ∪ right).card := by
    have intervals : (univ.filter fun s : Fin L =>
        (a+s.val)/L ≠ (b+s.val)/L ∧ (c+s.val)/L = (d+s.val)/L) =
        univ.filter fun s : Fin L => (a+s.val)%L ∈ commonPhaseCrossingOnlyResidues L a b c d := by
      ext s
      constructor
      · intro hit
        exact mem_filter.mpr ⟨mem_univ _,(phasedComparison_crossing_only_iff_mem_residues
          positive first second s).mp (mem_filter.mp hit).2⟩
      · intro hit
        exact mem_filter.mpr ⟨mem_univ _,(phasedComparison_crossing_only_iff_mem_residues
          positive first second s).mpr (mem_filter.mp hit).2⟩
    rw [intervals]
    exact card_common_phases_with_residue_in a positive _ (fun _ => commonPhaseCrossingOnlyResidues_lt)
  have apart : Disjoint left right := by
    apply disjoint_left.mpr
    intro x leftOn rightOn
    simp only [left,mem_Ico] at leftOn
    simp only [right,mem_Ico,max_le_iff,lt_min_iff] at rightOn
    omega
  rw [count,card_union_of_disjoint apart]
  simp only [left,right,Nat.card_Ico,commonPhaseCrossingOnlyCount]
  rfl


/-- When the two starts have equal rank residues, common offsets
give nested crossing events. Counting the offsets where the first
comparison crosses but the second stays gives the truncated difference
of their clipped rank spans. -/
theorem phasedComparison_crossing_only_count_of_equal_start_residue
    {a b c d L : ℕ} (positive : 0 < L) (first : a ≤ b) (second : c ≤ d)
    (start : a % L = c % L) :
    (univ.filter fun s : Fin L =>
      (a+s.val)/L ≠ (b+s.val)/L ∧ (c+s.val)/L = (d+s.val)/L).card =
      min L (b-a) - min L (d-c) := by
  classical
  let A := univ.filter fun s : Fin L => (a+s.val)/L ≠ (b+s.val)/L
  let B := univ.filter fun s : Fin L => (c+s.val)/L ≠ (d+s.val)/L
  have modEq (s : Fin L) : (a+s.val)%L = (c+s.val)%L := by
    rw [Nat.add_mod a, Nat.add_mod c, start]
  have left : A.card = min L (b-a) := phasedComparison_crossing_count positive first
  have right : B.card = min L (d-c) := phasedComparison_crossing_count positive second
  have form : (univ.filter fun s : Fin L =>
      (a+s.val)/L ≠ (b+s.val)/L ∧ (c+s.val)/L = (d+s.val)/L) = A \ B := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,A,B,not_not]
  rw [form,← left,← right]
  by_cases spans : min L (b-a) ≤ min L (d-c)
  · have included : A ⊆ B := by
      intro s on
      have hit := (phasedComparison_crosses_iff positive first).mp (mem_filter.mp on).2
      rw [modEq s] at hit
      exact mem_filter.mpr ⟨mem_univ _,(phasedComparison_crosses_iff positive second).mpr
        ((Nat.sub_le_sub_left spans L).trans hit)⟩
    rw [sdiff_eq_empty_iff_subset.mpr included,card_empty,Nat.sub_eq_zero_of_le (card_le_card included)]
  · have included : B ⊆ A := by
      intro s on
      have hit := (phasedComparison_crosses_iff positive second).mp (mem_filter.mp on).2
      rw [← modEq s] at hit
      exact mem_filter.mpr ⟨mem_univ _,(phasedComparison_crosses_iff positive first).mpr
        ((Nat.sub_le_sub_left (Nat.le_of_not_ge spans) L).trans hit)⟩
    exact card_sdiff_of_subset included


/-- The common-phase count of a crossing with a surviving reverse
comparison is bounded by either marginal count when start residues
differ, and by the exact nested-event count when they coincide. -/
theorem phasedComparison_crossing_only_count_le
    {a b c d L : ℕ} (positive : 0 < L) (first : a ≤ b) (second : c ≤ d) :
    (univ.filter fun s : Fin L =>
      (a+s.val)/L ≠ (b+s.val)/L ∧ (c+s.val)/L = (d+s.val)/L).card ≤
      if a % L = c % L then min L (b-a)-min L (d-c)
      else min (min L (b-a)) (L-min L (d-c)) := by
  by_cases equal : a % L = c % L
  · rw [ite_eq_left equal,phasedComparison_crossing_only_count_of_equal_start_residue positive first second equal]
  · rw [ite_eq_right equal]
    apply le_min
    · rw [← phasedComparison_crossing_count positive first]
      exact card_le_card fun s on => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp on).2.1⟩
    · let B := univ.filter fun s : Fin L => (c+s.val)/L ≠ (d+s.val)/L
      have balance : ((univ : Finset (Fin L)) \ B).card = L-min L (d-c) := by
        rw [card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_fin]
        rw [show B.card = min L (d-c) from phasedComparison_crossing_count positive second]
      rw [← balance]
      exact card_le_card fun s on => mem_sdiff.mpr ⟨mem_univ _,fun hit =>
        (mem_filter.mp hit).2 (mem_filter.mp on).2.2⟩


/-- Some common block phase has at most the mean crossing count over
all phases, measured by the sum of clipped rank spans. -/
theorem exists_phase_of_clipped_span_sum {E : Type*} (pairs : Finset E)
    (first last : E → ℕ) {L : ℕ} (positive : 0 < L)
    (ordered : ∀ e ∈ pairs, first e ≤ last e) :
    ∃ phase : Fin L,
      L*(pairs.filter fun e => (first e+phase.val)/L ≠ (last e+phase.val)/L).card ≤
        ∑ e ∈ pairs, min L (last e-first e) := by
  let crosses (phase : Fin L) (e : E) := (first e+phase.val)/L ≠ (last e+phase.val)/L
  let bound := ∑ e ∈ pairs, min L (last e-first e)
  have total : (∑ phase : Fin L, (pairs.filter (crosses phase)).card) = bound := calc
    _ = ∑ phase : Fin L, ∑ e ∈ pairs, if crosses phase e then 1 else 0 := by
      apply sum_congr rfl
      intro phase _
      simp only [card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ pairs, ∑ phase : Fin L, if crosses phase e then 1 else 0 := sum_comm
    _ = bound := by
      apply sum_congr rfl
      intro e on
      simpa only [crosses, card_eq_sum_ones, sum_filter] using
        phasedComparison_crossing_count (a := first e) (b := last e) positive (ordered e on)
  change ∃ phase : Fin L, L*(pairs.filter (crosses phase)).card ≤ bound
  by_contra! failed
  have present : (univ : Finset (Fin L)).Nonempty := ⟨⟨0,positive⟩,mem_univ _⟩
  have h := sum_lt_sum_of_nonempty present (fun phase _ => failed phase)
  have impossible : L*bound < L*bound := calc
    _ = ∑ _phase : Fin L, bound := by simp
    _ < ∑ phase : Fin L, L*(pairs.filter (crosses phase)).card := h
    _ = L*bound := by rw [← mul_sum,total]
  exact (lt_irrefl _ impossible)

local notation "Before" => SourceAudit.BeforeIn

/-- Protected ordered pairs in one overlong row. Every opposite
comparison is charged on the forward row, even if its reverse is cut. -/
noncomputable def halfSixShiftPhasePairs {n r L : ℕ} (rows : Fin r → List (Fin n))
    (i : Fin r) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun xy => L < (rows i).length ∧
    (ThreeBridgeCornerPairOn rows i xy.1 xy.2 ∨
      (Before rows i xy.1 xy.2 ∧ ∃ q, i ≠ q ∧ Before rows q xy.2 xy.1))

/-- Sum the protected spans clipped to the block width. -/
noncomputable def halfSixShiftSpanSum {n r : ℕ} (rows : Fin r → List (Fin n)) (L : ℕ) : ℕ :=
  ∑ i, ∑ xy ∈ halfSixShiftPhasePairs (L := L) rows i,
    min L ((rows i).idxOf xy.2-(rows i).idxOf xy.1)

/-- The distinct first endpoints of the protected crossings on a row. -/
noncomputable def halfSixShiftMarkedEndpoints {n r L : ℕ} (rows : Fin r → List (Fin n))
    (i : Fin r) (phase : Fin L) : Finset (Fin n) :=
  ((halfSixShiftPhasePairs (L := L) rows i).filter fun xy =>
    ((rows i).idxOf xy.1+phase.val)/L ≠ ((rows i).idxOf xy.2+phase.val)/L).image Prod.fst

/-- Any collection of phases supplies a mask by marking the first
endpoint of each protected crossing on its original row. -/
theorem exists_halfSixShiftPhaseCover_of_endpoint_counts {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (offset : Fin r → Fin L)
    (shortPhase : ∀ i, (rows i).length ≤ L → (offset i).val = 0) :
    ∃ original : Finset (Fin r × Fin n),
      ShiftedContiguousOppositeCover rows L (fun i => (offset i).val) original ∧
      (∀ i x y, ThreeBridgeCornerPairOn rows i x y →
        ((rows i).idxOf x+(offset i).val)/L ≠ ((rows i).idxOf y+(offset i).val)/L →
        (i,x) ∈ original ∨ (i,y) ∈ original) ∧
      original.card ≤ ∑ i, (halfSixShiftMarkedEndpoints rows i (offset i)).card := by
  classical
  let rank i v := (rows i).idxOf v
  let cross i (t : Fin L) (xy : Fin n × Fin n) :=
    (rank i xy.1+t.val)/L ≠ (rank i xy.2+t.val)/L
  let marked i := (halfSixShiftMarkedEndpoints rows i (offset i)).image fun x => (i,x)
  let original := univ.biUnion marked
  have hit {i x y} (pr : ThreeBridgeCornerPairOn rows i x y ∨
        (Before rows i x y ∧ ∃ q, i ≠ q ∧ Before rows q y x))
      (different : cross i (offset i) (x,y)) : (i,x) ∈ original := by
    have first : Before rows i x y := pr.elim ThreeBridgeCornerPairOn.before And.left
    have long : L < (rows i).length := by
      by_contra! short
      have off := shortPhase i short
      have xRank : rank i x < L := (List.idxOf_lt_length_of_mem first.1).trans_le short
      have yRank : rank i y < L := (List.idxOf_lt_length_of_mem first.2.1).trans_le short
      exact different (by
        change (rank i x+(offset i).val)/L = (rank i y+(offset i).val)/L
        simp [off, Nat.div_eq_of_lt xRank, Nat.div_eq_of_lt yRank])
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨x,mem_image.mpr ⟨(x,y),
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,long,pr⟩,different⟩,rfl⟩,rfl⟩⟩
  refine ⟨original,?_,?_,?_⟩
  · intro i q x y diff forward backward different _
    exact Or.inl (hit (Or.inr ⟨forward,q,diff,backward⟩) different)
  · intro i x y corner different
    exact Or.inl (hit (Or.inl corner) different)
  · exact (card_biUnion_le (s := (univ : Finset (Fin r))) (t := marked)).trans
      (sum_le_sum (fun i _ => card_image_le))

/-- Choose the offset independently on each long row. Mark the left
endpoints at the chosen offsets in at most the mean number of crossings. -/
theorem exists_halfSixShiftPhaseCover_of_span_sum {n r L : ℕ} (rows : Fin r → List (Fin n))
    (positive : 0 < L) :
    ∃ offset : Fin r → Fin L, ∃ original : Finset (Fin r × Fin n),
      (∀ i, (rows i).length ≤ L → (offset i).val = 0) ∧
      ShiftedContiguousOppositeCover rows L (fun i => (offset i).val) original ∧
      (∀ i x y, ThreeBridgeCornerPairOn rows i x y →
        ((rows i).idxOf x+(offset i).val)/L ≠ ((rows i).idxOf y+(offset i).val)/L →
        (i,x) ∈ original ∨ (i,y) ∈ original) ∧
      L*original.card ≤ halfSixShiftSpanSum rows L := by
  classical
  let pairs i := halfSixShiftPhasePairs (L := L) rows i
  let rank i v := (rows i).idxOf v
  let cross i (t : Fin L) (xy : Fin n × Fin n) :=
    (rank i xy.1+t.val)/L ≠ (rank i xy.2+t.val)/L
  have ordered (i : Fin r) (xy : Fin n × Fin n) (onPair : xy ∈ pairs i) :
      rank i xy.1 ≤ rank i xy.2 := by
    rcases (mem_filter.mp onPair).2.2 with corner | ⟨step,_⟩
    · exact corner.before.2.2.le
    · exact step.2.2.le
  have candidate (i : Fin r) : ∃ phase : Fin L,
      ((rows i).length ≤ L → phase.val = 0) ∧
      L*((pairs i).filter (cross i phase)).card ≤
        ∑ xy ∈ pairs i, min L (rank i xy.2-rank i xy.1) := by
    by_cases short : (rows i).length ≤ L
    · have empty : pairs i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro xy on
        exact (mem_filter.mp on).2.1.not_ge short
      exact ⟨⟨0,positive⟩,fun _ => rfl,by simp [empty]⟩
    · obtain ⟨phase, h⟩ := exists_phase_of_clipped_span_sum (pairs i) (fun xy => rank i xy.1)
        (fun xy => rank i xy.2) positive (ordered i)
      exact ⟨phase,fun condition => (short condition).elim,h⟩
  choose offset shortPhase charge using candidate
  obtain ⟨original,opposite,corners,card⟩ :=
    exists_halfSixShiftPhaseCover_of_endpoint_counts rows offset shortPhase
  refine ⟨offset,original,shortPhase,opposite,corners,?_⟩
  calc
    L*original.card ≤ L*(∑ i, ((pairs i).filter (cross i (offset i))).card) :=
      Nat.mul_le_mul_left L (card.trans (sum_le_sum fun _ _ => card_image_le))
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => charge i

/-- Choosing each phase by averaging supplies the indexed half-six
bound when all allowed offsets fit the charged row count. -/
theorem regularization_list_output_average_half_six_of_averaged_shift_cover
    {n p r D L Q : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (countBound : Q ≤ p)
    (rowFit : ∀ offset : Fin r → Fin L,
      (∀ i, (rows i).length ≤ L → (offset i).val = 0) →
      occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ Q)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixShiftSpanSum rows L + L*(16*(D*vertices.card + L*Q)) ≤ L*(63*M)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 64*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨offset,original,short,opp,corners,span⟩ :=
    exists_halfSixShiftPhaseCover_of_span_sum rows positive
  have within := (rowFit offset short).trans countBound
  apply regularization_list_output_average_half_six_of_shifted_contiguous_covers
    rows simple half (fun i => (offset i).val) positive within
    vertices support degree original opp corners
  apply (Nat.mul_le_mul_left_iff positive).mp
  calc
    _ = 64*(L*original.card)+
        L*(16*(D*vertices.card + L*occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val))) := by ring
    _ ≤ 64*halfSixShiftSpanSum rows L + L*(16*(D*vertices.card + L*Q)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left 64 span)
        (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 16
          (Nat.add_le_add_left (Nat.mul_le_mul_left L (rowFit offset short)) _)))
    _ ≤ _ := chargeBudget

/-- Choosing each phase by averaging supplies the distinct nonempty half-six
bound when all allowed offsets fit the charged row count. -/
theorem regularization_literal_output_average_half_six_of_averaged_shift_cover
    {n p r D L Q : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < L) (countBound : Q ≤ p)
    (rowFit : ∀ offset : Fin r → Fin L,
      (∀ i, (rows i).length ≤ L → (offset i).val = 0) →
      occupiedShiftedHalfSixBlockCount rows L (fun i => (offset i).val) ≤ Q)
    (vertexMass : n ≤ ∑ i, (rows i).length) (dense : p ≤ ∑ i, (rows i).length) (pCap : p ≤ n^2)
    (vertices : Finset (Fin n)) (support : ∀ i v, v ∈ rows i → v ∈ vertices)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (chargeBudget : let M := ∑ i, (rows i).length
      64*halfSixShiftSpanSum rows L + L*(16*(D*vertices.card + L*Q)) ≤ L*(63*M)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vf,q,qf,clean,distinct,present,legal,free,retained,within,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (half := true) (k := 6)
      (retention := 64) (by decide) hn hp vertexMass dense pCap
      (regularization_list_output_average_half_six_of_averaged_shift_cover rows simple half
        positive countBound rowFit vertices support degree chargeBudget)
  exact ⟨v,vf,q,qf,clean,distinct,fun i => ⟨present i,legal i⟩,free,retained,within,caps⟩

end OnlineReachabilityPreservers
