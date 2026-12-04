import OnlineReachabilityPreservers.FullSevenResidualTriangleSpans

/-! Average the simultaneous phase conditions for the three comparisons of
each surviving cyclic triangle, while paying for the actual shifted cuts. -/

namespace OnlineReachabilityPreservers

open Finset

private theorem shifted_div_cross_iff {L a b : ℕ} (positive : 0 < L) (ordered : a ≤ b)
    (offset : Fin L) :
    (a+offset.val)/L ≠ (b+offset.val)/L ↔ L-(b-a) ≤ (a+offset.val)%L := by
  have increase := Nat.div_le_div_right (c := L) (Nat.add_le_add_right ordered offset.val)
  have next := Nat.div_add_mod (a+offset.val) L
  have equal : a+offset.val+(b-a) = b+offset.val := by omega
  constructor
  · intro different
    have gaps : (a+offset.val)/L+1 ≤ (b+offset.val)/L := by omega
    have onNext := (Nat.le_div_iff_mul_le positive).mp gaps
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((a+offset.val)/L)] at onNext
    omega
  · intro remainder different
    have onNext : ((a+offset.val)/L+1)*L ≤ b+offset.val := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((a+offset.val)/L)]
      omega
    have gaps := (Nat.le_div_iff_mul_le positive).mpr onNext
    omega

private noncomputable def shiftedResidue {L : ℕ} (positive : 0 < L) (a : ℕ) : Fin L ≃ Fin L :=
  Equiv.ofBijective (fun t => ⟨(a+t.val)%L, Nat.mod_lt _ positive⟩)
    (Function.Injective.bijective_of_finite (fun x y same =>
      Fin.ext (by
        have congruent := Nat.ModEq.add_left_cancel' a (congrArg Fin.val same)
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using congruent)))

theorem shifted_div_cross_card_exact {L a b : ℕ} (positive : 0 < L) (ordered : a ≤ b) :
    ((univ : Finset (Fin L)).filter
      (fun t => (a+t.val)/L ≠ (b+t.val)/L)).card = min L (b-a) := by
  classical
  let src := (univ : Finset (Fin L)).filter fun t => (a+t.val)/L ≠ (b+t.val)/L
  let residues := (univ : Finset (Fin L)).filter fun t => L-(b-a) ≤ t.val
  have region : src.map (shiftedResidue positive a).toEmbedding = residues := by
    ext v
    rw [mem_map]
    constructor
    · rintro ⟨t, inSrc, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, (shifted_div_cross_iff positive ordered t).mp (mem_filter.mp inSrc).2⟩
    · intro inside
      let t := (shiftedResidue positive a).symm v
      have eq : shiftedResidue positive a t = v := (shiftedResidue positive a).apply_symm_apply v
      have bound : L-(b-a) ≤ (a+t.val)%L := by
        change L-(b-a) ≤ (shiftedResidue positive a t).val
        rw [eq]
        exact (mem_filter.mp inside).2
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, (shifted_div_cross_iff positive ordered t).mpr bound⟩, eq⟩
  have count : residues.card = (Ico (L-(b-a)) L).card := by
    have values : residues.map ⟨Fin.val, Fin.val_injective⟩ = Ico (L-(b-a)) L := by
      ext n
      rw [mem_map, mem_Ico]
      constructor
      · rintro ⟨t, inside, rfl⟩
        exact ⟨(mem_filter.mp inside).2, t.isLt⟩
      · rintro ⟨lower, upper⟩
        exact ⟨⟨n,upper⟩, mem_filter.mpr ⟨mem_univ _, lower⟩, rfl⟩
    rw [← values, card_map]
  have result : src.card = (Ico (L-(b-a)) L).card := by rw [← count, ← region, card_map]
  change src.card = min L (b-a)
  rw [result, Nat.card_Ico]
  omega

theorem shifted_div_same_card_exact {L a b : ℕ} (positive : 0 < L) (ordered : a ≤ b) :
    ((univ : Finset (Fin L)).filter (fun t => (a+t.val)/L = (b+t.val)/L)).card = L-(b-a) := by
  classical
  have both := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin L))) (fun t => (a+t.val)/L = (b+t.val)/L)
  rw [shifted_div_cross_card_exact positive ordered, card_univ, Fintype.card_fin] at both
  omega

/-- Prescribing phase sets at three distinct rows leaves all other rows independent. -/
theorem shifted_offsets_three_rows_card {I : Type*} [DecidableEq I] [Fintype I] {L : ℕ}
    {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (closing first second : Finset (Fin L)) :
    ((univ : Finset (I → Fin L)).filter
      (fun offset => offset i ∈ closing ∧ offset j ∈ first ∧ offset k ∈ second)).card =
      closing.card * first.card * second.card * L^(Fintype.card I-3) := by
  classical
  let slots (r : I) := if r = i then closing else if r = j then first else if r = k then second else univ
  have choices : ((univ : Finset (I → Fin L)).filter
      (fun offset => offset i ∈ closing ∧ offset j ∈ first ∧ offset k ∈ second)) = Fintype.piFinset slots := by
    ext f
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, hi, hj, hk⟩ r
      rcases eq_or_ne r i with rfl | ri
      · simpa only [slots, ite_eq_left rfl] using hi
      rcases eq_or_ne r j with rfl | rj
      · simpa [slots, ij.symm] using hj
      rcases eq_or_ne r k with rfl | rk
      · simpa [slots, ik.symm, jk.symm] using hk
      · simp [slots, ri, rj, rk]
    · intro every
      exact ⟨mem_univ _, by simpa only [slots, ite_eq_left rfl] using every i,
        by simpa [slots, ij.symm] using every j,
        by simpa [slots, ik.symm, jk.symm] using every k⟩
  rw [choices, Fintype.card_piFinset]
  let a : Finset I := univ.erase i
  let b := a.erase j
  let c := b.erase k
  have hj : j ∈ a := by simp [a, ij.symm]
  have hk : k ∈ b := by simp [b, a, ik.symm, jk.symm]
  have remaining : (∏ r ∈ c, (slots r).card) = L^c.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro r inside
    simp only [c, b, a, mem_erase, mem_univ, and_true] at inside
    simp [slots, inside.1, inside.2.1, inside.2.2]
  have count : c.card = Fintype.card I - 3 := by
    rw [show c = ((univ.erase i).erase j).erase k by rfl]
    rw [card_erase_of_mem hk, card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ]
    omega
  change (∏ r ∈ (univ : Finset I), (slots r).card) = _
  calc
    _ = (∏ r ∈ a, (slots r).card) * (slots i).card := (prod_erase_mul _ _ (mem_univ i)).symm
    _ = (∏ r ∈ b, (slots r).card) * (slots j).card * (slots i).card := by
      rw [prod_erase_mul _ _ hj]
    _ = (∏ r ∈ c, (slots r).card) * (slots k).card * (slots j).card * (slots i).card := by
      rw [prod_erase_mul _ _ hk]
    _ = _ := by simp [remaining, count, slots, ij.symm, ik.symm, jk.symm]; ring

theorem shifted_offsets_sum_single_row {I : Type*} [DecidableEq I] [Fintype I] {L : ℕ}
    (i : I) (cost : Fin L → ℕ) :
    (∑ offset : I → Fin L, cost (offset i)) = L^(Fintype.card I-1)*(∑ t, cost t) := by
  let other := {j : I // j ≠ i} → Fin L
  let e := Equiv.funSplitAt i (Fin L)
  have tally : Fintype.card other = L^(Fintype.card I-1) := by
    have singleton : ((univ : Finset I).filter (fun j => j = i)) = {i} := by ext; simp
    have count : Fintype.card {j : I // j ≠ i} = Fintype.card I-1 := by
      rw [Fintype.card_subtype_compl (fun j : I => j = i), Fintype.card_subtype, singleton, card_singleton]
    change Fintype.card ({j : I // j ≠ i} → Fin L) = _
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, count]
  calc
    _ = ∑ both : Fin L × other, cost both.1 := (Equiv.sum_comp e (fun both => cost both.1))
    _ = _ := by
      rw [Fintype.sum_prod_type, mul_sum]
      apply sum_congr rfl
      intro t _
      simp only [sum_const, card_univ, tally, nsmul_eq_mul]
      rfl

theorem shifted_offsets_sum_cuts {I : Type*} [DecidableEq I] [Fintype I] {L : ℕ}
    (positive : 0 < L) (len : I → ℕ) :
    (∑ offset : I → Fin L, (shiftedRankCuts len offset).card) =
      L^(Fintype.card I-1)*(∑ i, if L < len i then len i-1 else 0) := by
  classical
  let rowCuts (i : I) (t : Fin L) := (univ : Finset (Fin (len i))).filter (fun c =>
    L < len i ∧ c.val+1 < len i ∧ (c.val+1+t.val)%L = 0)
  have cutEq (offset : I → Fin L) : (shiftedRankCuts len offset).card =
      ∑ i, (rowCuts i (offset i)).card := by
    have cutSet : shiftedRankCuts len offset = (univ : Finset I).sigma fun i => rowCuts i (offset i) := by
      ext ⟨i,c⟩
      simp [shiftedRankCuts, rowCuts, and_comm]
    rw [cutSet, card_sigma]
  simp_rw [cutEq]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show (∑ offset : I → Fin L, (rowCuts i (offset i)).card) =
      L^(Fintype.card I-1)*(∑ t, (rowCuts i t).card) from
    shifted_offsets_sum_single_row i (fun t => (rowCuts i t).card)]
  rw [show (∑ t : Fin L, (rowCuts i t).card) = _ from shifted_row_cut_card_sum positive (len i)]

/-- Jointly average actual cuts and events that prescribe phases on three rows. -/
theorem exists_shifted_offsets_with_joint_event_budget {I A : Type*} [DecidableEq I] [Fintype I]
    {L : ℕ} (positive : 0 < L) (enough : 3 ≤ Fintype.card I) (len : I → ℕ)
    (cutWeight eventWeight : ℕ) (items : Finset A) (i j k : A → I)
    (distinct : ∀ a ∈ items, i a ≠ j a ∧ i a ≠ k a ∧ j a ≠ k a)
    (first second third : A → Finset (Fin L)) :
    ∃ offset : I → Fin L,
      L^3*(cutWeight*(shiftedRankCuts len offset).card + eventWeight*(items.filter (fun a =>
        offset (i a) ∈ first a ∧ offset (j a) ∈ second a ∧ offset (k a) ∈ third a)).card) ≤
      L^2*(cutWeight*(∑ r, if L < len r then len r-1 else 0))+
        eventWeight*(∑ a ∈ items, (first a).card*(second a).card*(third a).card) := by
  classical
  let active (offset : I → Fin L) (a : A) :=
    offset (i a) ∈ first a ∧ offset (j a) ∈ second a ∧ offset (k a) ∈ third a
  let T := ∑ a ∈ items, (first a).card*(second a).card*(third a).card
  let U := ∑ r, if L < len r then len r-1 else 0
  let cost (offset : I → Fin L) := L^3*(cutWeight*(shiftedRankCuts len offset).card+
    eventWeight*(items.filter (active offset)).card)
  let budget := L^2*(cutWeight*U)+eventWeight*T
  have eventSum : ∑ offset : I → Fin L, (items.filter (active offset)).card = L^(Fintype.card I-3)*T := by
    calc
      _ = ∑ a ∈ items, ((univ : Finset (I → Fin L)).filter fun offset => active offset a).card := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a on
        obtain ⟨ij, ik, jk⟩ := distinct a on
        rw [show ((univ : Finset (I → Fin L)).filter fun offset => active offset a).card =
          (first a).card*(second a).card*(third a).card*L^(Fintype.card I-3) from
          shifted_offsets_three_rows_card ij ik jk (first a) (second a) (third a)]
        ac_rfl
  have countOffsets : Fintype.card (I → Fin L) = L^(Fintype.card I) := by
    simp [Fintype.card_pi]
  have cutsFactor : L^(Fintype.card I-1) = L^(Fintype.card I-3)*L^2 := by
    rw [← pow_add]; congr 1; omega
  have totalFactor : L^(Fintype.card I-3)*L^3 = L^(Fintype.card I) := by
    rw [← pow_add]; congr 1; omega
  have sumCost : ∑ offset : I → Fin L, cost offset = ∑ _ : I → Fin L, budget := by
    simp only [cost, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
      shifted_offsets_sum_cuts positive len, eventSum]
    change L^3*(cutWeight*(L^(Fintype.card I-1)*U)+eventWeight*(L^(Fintype.card I-3)*T)) =
      Fintype.card (I → Fin L)*(L^2*(cutWeight*U)+eventWeight*T)
    rw [countOffsets]
    rw [cutsFactor, ← totalFactor]
    ring
  have nonempty : (univ : Finset (I → Fin L)).Nonempty :=
    ⟨fun _ => ⟨0,positive⟩, mem_univ _⟩
  obtain ⟨offset, _, good⟩ := exists_le_of_sum_le nonempty sumCost.le
  exact ⟨offset, good⟩

local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex

/-- A cyclic comparison triple with a distinguished closing row. -/
structure TriangleShiftPattern (I V : Type*) where
  closing : I
  first : I
  second : I
  x : V
  y : V
  z : V
  deriving Fintype

variable {I V : Type*} [DecidableEq V] [LinearOrder I] [Fintype I] [Fintype V]

noncomputable def survivingTriangleShiftPatterns (paths : I → List V) (initial : Finset (I × V)) :
    Finset (TriangleShiftPattern I V) := by
  classical
  let kept := erasePieceIncidences paths initial
  exact univ.filter fun t => t.closing ≠ t.first ∧ t.closing ≠ t.second ∧ t.first ≠ t.second ∧
    Before kept t.closing t.x t.y ∧ Before kept t.first t.y t.z ∧ Before kept t.second t.z t.x

def shiftedCrossingPhases (L len a b : ℕ) : Finset (Fin L) :=
  if L < len then univ.filter (fun t : Fin L => (a+t.val)/L ≠ (b+t.val)/L) else ∅

def shiftedTogetherPhases (L len a b : ℕ) : Finset (Fin L) :=
  if L < len then univ.filter (fun t : Fin L => (a+t.val)/L = (b+t.val)/L) else univ

theorem shiftedCrossingPhases_card {L len a b : ℕ} (positive : 0 < L) (ordered : a ≤ b) :
    (shiftedCrossingPhases L len a b).card = if L < len then min L (b-a) else 0 := by
  by_cases long : L < len
  · simp only [shiftedCrossingPhases, ite_eq_left long, shifted_div_cross_card_exact positive ordered]
  · simp [shiftedCrossingPhases, long]

theorem shiftedTogetherPhases_card {L len a b : ℕ} (positive : 0 < L) (ordered : a ≤ b) :
    (shiftedTogetherPhases L len a b).card = if L < len then L-(b-a) else L := by
  by_cases long : L < len
  · simp only [shiftedTogetherPhases, ite_eq_left long, shifted_div_same_card_exact positive ordered]
  · simp [shiftedTogetherPhases, long]

omit [Fintype V] in
private theorem same_shifted_quotient_of_mem_shifted_piece {paths : I → List V}
    (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    {j : PackedBlockIndex (shiftedRankCuts (fun i => (paths i).length) offset)} {x y : V}
    (xOn : x ∈ packedPathPiece indexes _ j) (yOn : y ∈ packedPathPiece indexes _ j)
    (forward : Before paths j.fst x y) :
    offset j.fst ∈ shiftedTogetherPhases L (paths j.fst).length ((paths j.fst).idxOf x) ((paths j.fst).idxOf y) := by
  let i := j.fst
  let len (i : I) := (paths i).length
  let cuts := shiftedRankCuts len offset
  obtain ⟨xOn, xTag⟩ := (mem_packedPathPiece indexes cuts j x).mp xOn
  obtain ⟨yOn, yTag⟩ := (mem_packedPathPiece indexes cuts j y).mp yOn
  by_cases long : L < len i
  · rw [packedPathBlock_mem indexes cuts xOn] at xTag
    rw [packedPathBlock_mem indexes cuts yOn] at yTag
    let xPos := indexes.rank i ⟨x, xOn⟩
    let yPos := indexes.rank i ⟨y, yOn⟩
    have xBound : xPos ≤ yPos := by
      change xPos.val ≤ yPos.val
      simpa only [xPos, yPos, ordered] using forward.2.2.le
    have same := (rankBlock_shifted_eq_iff_equal_div len positive offset long xBound).mp (xTag.trans yTag.symm)
    rw [shiftedTogetherPhases, ite_eq_left long]
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [xPos, yPos, ordered] using same⟩
  · rw [shiftedTogetherPhases, ite_eq_right long]
    exact mem_univ _

def TriangleShiftPattern.closingPhases (t : TriangleShiftPattern I V) (paths : I → List V) (L : ℕ) :
    Finset (Fin L) :=
  shiftedCrossingPhases L (paths t.closing).length ((paths t.closing).idxOf t.x) ((paths t.closing).idxOf t.y)

def TriangleShiftPattern.firstPhases (t : TriangleShiftPattern I V) (paths : I → List V) (L : ℕ) :
    Finset (Fin L) :=
  shiftedTogetherPhases L (paths t.first).length ((paths t.first).idxOf t.y) ((paths t.first).idxOf t.z)

def TriangleShiftPattern.secondPhases (t : TriangleShiftPattern I V) (paths : I → List V) (L : ℕ) :
    Finset (Fin L) :=
  shiftedTogetherPhases L (paths t.second).length ((paths t.second).idxOf t.z) ((paths t.second).idxOf t.x)

noncomputable def activeTriangleShiftPatterns (paths : I → List V) (initial : Finset (I × V))
    {L : ℕ} (offset : I → Fin L) : Finset (TriangleShiftPattern I V) :=
  (survivingTriangleShiftPatterns paths initial).filter fun t =>
    offset t.closing ∈ t.closingPhases paths L ∧ offset t.first ∈ t.firstPhases paths L ∧
      offset t.second ∈ t.secondPhases paths L

theorem SplitCyclicTriangle.to_active_shift_pattern
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (offset : I → Fin L)
    (initial : Finset (I × V))
    (tri : let cuts := shiftedRankCuts (fun i => (paths i).length) offset
           let pieces := packedPathPiece indexes cuts
           SplitCyclicTriangle paths
             (erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)) (·.fst)) :
    (⟨tri.closingEndPiece.fst, tri.firstPiece.fst, tri.secondPiece.fst, tri.x, tri.y, tri.z⟩ :
      TriangleShiftPattern I V) ∈ activeTriangleShiftPatterns paths initial offset := by
  classical
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let pieces := packedPathPiece indexes cuts
  let parent (i : PackedBlockIndex cuts) := i.fst
  let dropped := liftOriginalIncidenceMask pieces parent initial
  let kept := erasePieceIncidences pieces dropped
  let surviving := erasePieceIncidences paths initial
  have contiguous := packedPathPiece_disjointContiguousPieces_of_original_ranks indexes ordered cuts
  obtain ⟨closing, first, last⟩ := tri.comparisons_in_erased_original contiguous simple initial
  have side {j x y} (h : Before kept j x y) (step : Before surviving (parent j) x y) :
      offset (parent j) ∈ shiftedTogetherPhases L (paths (parent j)).length
        ((paths (parent j)).idxOf x) ((paths (parent j)).idxOf y) := by
    have original := listBefore_of_sublist (simple (parent j))
      (erasePieceIncidences_sublist paths initial (parent j)) step
    have sub := erasePieceIncidences_sublist pieces dropped j
    exact same_shifted_quotient_of_mem_shifted_piece indexes ordered positive offset
      (sub.subset h.1) (sub.subset h.2.1) original
  have forward : Before paths tri.closingStartPiece.fst tri.x tri.y := by
    rw [tri.sameClosingRow]
    exact tri.closing
  have xOn := (erasePieceIncidences_sublist pieces dropped _).subset tri.xInStart
  have yOn := (erasePieceIncidences_sublist pieces dropped _).subset tri.yInEnd
  obtain ⟨long, cross⟩ := divided_rank_ne_of_distinct_shifted_pieces indexes ordered positive offset
    tri.separated tri.sameClosingRow xOn yOn forward
  rw [tri.sameClosingRow] at long cross
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _, tri.firstDifferent, tri.secondDifferent, tri.legsDifferent,
    closing, first, last⟩, ?_, side tri.first first, side tri.second last⟩
  change offset tri.closingEndPiece.fst ∈ shiftedCrossingPhases L (paths tri.closingEndPiece.fst).length
    ((paths tri.closingEndPiece.fst).idxOf tri.x) ((paths tri.closingEndPiece.fst).idxOf tri.y)
  rw [shiftedCrossingPhases, ite_eq_left long]
  exact mem_filter.mpr ⟨mem_univ _, cross⟩

/-- The sum of the three phase-set size products over the surviving triangles. -/
noncomputable def survivingTriangleJointPhaseCharge (paths : I → List V) (L : ℕ)
    (initial : Finset (I × V)) : ℕ :=
  ∑ t ∈ survivingTriangleShiftPatterns paths initial,
    (t.closingPhases paths L).card*(t.firstPhases paths L).card*(t.secondPhases paths L).card

theorem exists_shifted_residual_pairs_with_joint_triangle_budget
    {paths : I → List V} (indexes : PackedPathRanks paths)
    (ordered : ∀ i (x : {x : V // x ∈ paths i}), (indexes.rank i x).val = (paths i).idxOf x.val)
    (simple : ∀ i, (paths i).Nodup) {L : ℕ} (positive : 0 < L) (enough : 3 ≤ Fintype.card I)
    (cutWeight pairWeight : ℕ) (initial : Finset (I × V)) :
    ∃ offset : I → Fin L,
      let cuts := shiftedRankCuts (fun i => (paths i).length) offset
      let pieces := packedPathPiece indexes cuts
      let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
      L^3*(cutWeight*cuts.card+pairWeight*(splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤
        L^2*(cutWeight*(∑ i, if L < (paths i).length then (paths i).length-1 else 0))+
          (pairWeight*2)*survivingTriangleJointPhaseCharge paths L initial := by
  classical
  let items := survivingTriangleShiftPatterns paths initial
  obtain ⟨offset, bound⟩ := exists_shifted_offsets_with_joint_event_budget positive enough
    (fun i => (paths i).length) cutWeight (pairWeight*2) items
    TriangleShiftPattern.closing TriangleShiftPattern.first TriangleShiftPattern.second
    (fun t on => let h := (mem_filter.mp on).2; ⟨h.1,h.2.1,h.2.2.1⟩)
    (fun t => t.closingPhases paths L) (fun t => t.firstPhases paths L) (fun t => t.secondPhases paths L)
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let pieces := packedPathPiece indexes cuts
  let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
  let active := activeTriangleShiftPatterns paths initial offset
  let pairs (t : TriangleShiftPattern I V) : Finset (I × I) := {(t.closing,t.first), (t.closing,t.second)}
  have inclusion : splitCyclicTriangleRowPairs paths kept (·.fst) ⊆ active.biUnion pairs := by
    intro pair on
    obtain ⟨_, tri, row, other⟩ := mem_filter.mp on
    refine mem_biUnion.mpr ⟨⟨tri.closingEndPiece.fst, tri.firstPiece.fst, tri.secondPiece.fst, tri.x, tri.y, tri.z⟩,
      tri.to_active_shift_pattern indexes ordered simple positive offset initial, ?_⟩
    simp only [pairs, mem_insert, mem_singleton]
    exact other.elim (fun eq => Or.inl (Prod.ext row eq)) (fun eq => Or.inr (Prod.ext row eq))
  have pairBound : (splitCyclicTriangleRowPairs paths kept (·.fst)).card ≤ 2*active.card := by
    calc
      _ ≤ (active.biUnion pairs).card := card_le_card inclusion
      _ ≤ ∑ t ∈ active, (pairs t).card := card_biUnion_le
      _ ≤ ∑ _ ∈ active, 2 := sum_le_sum (fun t _ => card_insert_le _ _ |>.trans (by simp))
      _ = _ := by simp [mul_comm]
  have multiply := Nat.mul_le_mul_left pairWeight pairBound
  rw [← Nat.mul_assoc] at multiply
  exact ⟨offset, (Nat.mul_le_mul_left _ (Nat.add_le_add_left multiply _)).trans bound⟩

/-- Use any averaged residual-pair bound at the original width to pay for
the same fixed cut and deletion budgets. -/
theorem regularization_list_frozen_full_seven_of_scaled_pair_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (charge : ℕ → ℕ)
    (chooseOffsets : ∀ {L : ℕ}, 0 < L → 3 ≤ Fintype.card (Fin p) →
      let M := ∑ i, (paths i).length
      let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
      ∃ offset : Fin p → Fin L,
        let cuts := shiftedRankCuts (fun i => (paths i).length) offset
        let pieces := packedPathPiece indexes cuts
        let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
        L^3*(62*M*cuts.card+117*p*(splitCyclicTriangleRowPairs paths kept (·.fst)).card) ≤
          L^2*(62*M*(∑ i, if L < (paths i).length then (paths i).length-1 else 0))+117*p*charge L)
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+charge L) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (paths i).length
  let L := 4*M/p
  by_cases low : M ≤ 8*max n p
  · obtain ⟨v,vFit,q,qFit,clean,legal,cleanFree,keep,upper,caps⟩ :=
      regularization_list_frozen_low_mass paths simple free.halfFree (by decide) hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,legal,cleanFree,by omega,upper,caps⟩
  have high := Nat.lt_of_not_ge low
  have enoughP : 8*p ≤ M := by
    have largest := Nat.le_max_right n p
    omega
  have enoughN : 8*n ≤ M := by
    have largest := Nat.le_max_left n p
    omega
  have three : 3 ≤ Fintype.card (Fin p) := by
    rw [Fintype.card_fin]
    by_contra! small
    have capacity : M ≤ p*n := calc
      _ ≤ ∑ _ : Fin p, n := sum_le_sum (fun i _ => by
        rw [← List.toFinset_card_of_nodup (simple i)]
        exact (card_le_univ _).trans_eq (Fintype.card_fin _))
      _ = _ := by simp
    have limit : p*n ≤ 8*n := Nat.mul_le_mul_right n (by omega)
    have largest := Nat.le_max_left n p
    omega
  have positive : 0 < L := (four_average_width hp long).1
  let indexes := originalPackedPathRanksOfUnique paths simple (@unique)
  obtain ⟨offset, avg⟩ := chooseOffsets positive three
  let cuts := shiftedRankCuts (fun i => (paths i).length) offset
  let pieces := packedPathPiece indexes cuts
  let kept := erasePieceIncidences pieces (liftOriginalIncidenceMask pieces (·.fst) initial)
  let Q := (splitCyclicTriangleRowPairs paths kept (·.fst)).card
  let W := charge L
  have cutAverage : (∑ i, (if L < (paths i).length then (paths i).length-1 else 0)) ≤ M :=
    sum_le_sum (fun i _ => by split <;> omega)
  have floor : 31*M ≤ 8*(L*p) := by
    have wide := four_average_width_product hp (M := M)
    change 31*M ≤ 8*((4*M/p)*p)
    omega
  have cutPay : L^2*(62*M*M) ≤ 16*p*L^3*M := by
    have scaled := Nat.mul_le_mul_right (2*M*L^2) floor
    convert scaled using 1 <;> ring
  have spanPay : 117*p*(L^3*initial.card+W) ≤ 39*p*L^3*M := by
    have scaled := Nat.mul_le_mul_left (39*p) (span high)
    convert scaled using 1 <;> ring
  have budget : L^3*(62*M*cuts.card+117*p*(initial.card+Q)) ≤ L^3*(55*p*M) := by
    calc
      _ = L^3*(62*M*cuts.card+117*p*Q)+117*p*L^3*initial.card := by ring
      _ ≤ (L^2*(62*M*M)+117*p*W)+117*p*L^3*initial.card :=
        Nat.add_le_add_right (avg.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cutAverage)) _)) _
      _ = L^2*(62*M*M)+117*p*(L^3*initial.card+W) := by ring
      _ ≤ 16*p*L^3*M+39*p*L^3*M := Nat.add_le_add cutPay spanPay
      _ = _ := by ring
  have pay := Nat.le_of_mul_le_mul_left budget (pow_pos positive 3)
  exact regularization_list_frozen_full_seven_of_weighted_residual_pair_budget paths simple (@unique)
    free hn hp enoughN long initial cuts (packedPathPiece_shifted_length simple indexes positive offset) pay

theorem regularization_list_frozen_full_seven_of_joint_triangle_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+2*survivingTriangleJointPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 7 ∧
      M ≤ 104*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_full_seven_of_scaled_pair_budget paths simple (@unique)
    free hn hp dense long initial (fun L => 2*survivingTriangleJointPhaseCharge paths L initial)
    (fun {_} positive three => by
      simpa only [Nat.mul_assoc] using exists_shifted_residual_pairs_with_joint_triangle_budget
        (originalPackedPathRanksOfUnique paths simple (@unique)) (fun _ _ => rfl) simple positive three
        (62*(∑ i, (paths i).length)) (117*p) initial)
    span

theorem regularization_literal_frozen_full_seven_of_joint_triangle_budget {n p : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (nonempty : ∀ i, paths i ≠ []) (simple : ∀ i, (paths i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ paths i → x ∈ paths j →
      y ∈ paths i → y ∈ paths j → x = y)
    (free : BridgeFree (Before paths) 7)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (initial : Finset (Fin p × Fin n))
    (span : let M := ∑ i, (paths i).length; let L := 4*M/p
      8*max n p < M → 3*(L^3*initial.card+2*survivingTriangleJointPhaseCharge paths L initial) ≤ L^3*M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      BridgeFree (Before clean) 7 ∧ M ≤ 104*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (half := false) (k := 7) (retention := 104)
    paths distinct nonempty simple free (by decide) hn hp dense (by decide) fun long =>
      regularization_list_frozen_full_seven_of_joint_triangle_budget paths simple (@unique)
        free hn hp dense long initial span

end OnlineReachabilityPreservers
