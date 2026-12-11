import OnlineReachabilityPreservers.HalfSixShiftedReflectionEqualSpan
import OnlineReachabilityPreservers.HalfBridgePairGroups
import OnlineReachabilityPreservers.HalfSixShiftedReflectionOptimalRowwiseBandDebit

namespace OnlineReachabilityPreservers

namespace PaddedReflectionCycle

open Finset
open scoped BigOperators Classical

local notation "Before" => SourceAudit.BeforeIn

private def cycleBlock (lo : ℕ) (fits : lo + 16 ≤ 69) : List (Fin 69) :=
  List.ofFn (fun i : Fin 16 => ⟨lo + i.val, by omega⟩)

/-- Four rows with reversed blocks on the edges of a cycle. Five labels belong only to the last row. -/
def paddedCycleRows : Fin 4 → List (Fin 69) :=
  ![cycleBlock 0 (by decide) ++ cycleBlock 16 (by decide),
    (cycleBlock 0 (by decide)).reverse ++ cycleBlock 32 (by decide),
    (cycleBlock 32 (by decide)).reverse ++ cycleBlock 48 (by decide),
    (cycleBlock 16 (by decide)).reverse ++ [64,65,66,67,68] ++ (cycleBlock 48 (by decide)).reverse]

private def paddedCycleGroup (v : Fin 69) : Fin 4 × Fin 4 :=
  if v.val < 16 then (0, 1)
  else if v.val < 32 then (0, 3)
  else if v.val < 48 then (1, 2)
  else if v.val < 64 then (2, 3)
  else (1, 3)

local instance (i : Fin 4) (x y : Fin 69) : Decidable (Before paddedCycleRows i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

private theorem paddedCycleGroup_ordered : ∀ v, (paddedCycleGroup v).1 < (paddedCycleGroup v).2 := by
  decide +kernel

private theorem paddedCycleRows_mem_group :
    ∀ (r : Fin 4) (x : Fin 69), x ∈ paddedCycleRows r →
      r = (paddedCycleGroup x).1 ∨ r = (paddedCycleGroup x).2 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem paddedCycleRows_advances :
    ∀ (r : Fin 4) (x y : Fin 69), Before paddedCycleRows r x y →
      toLex (paddedCycleGroup x) ≤ toLex (paddedCycleGroup y) := by
  intro r
  fin_cases r <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem paddedCycleRows_reverseWithin :
    ∀ (i j : Fin 4) (x y : Fin 69),
      i ≠ j → paddedCycleGroup x = paddedCycleGroup y →
      Before paddedCycleRows i x y → ¬ Before paddedCycleRows j x y := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The padded cycle excludes paper half-bridges of every size. -/
theorem paddedCycleRows_halfFree (cutoff : ℕ) :
    HalfBridgeFree (Before paddedCycleRows) cutoff :=
  halfBridgeFree_of_pair_group_order paddedCycleGroup paddedCycleGroup_ordered
    (fun both => ⟨paddedCycleRows_mem_group _ _ both.1, paddedCycleRows_mem_group _ _ both.2.1⟩)
    (fun before => paddedCycleRows_advances _ _ _ before)
    (fun apart same source target => paddedCycleRows_reverseWithin _ _ _ _ apart same source target) cutoff


/-- The four shared blocks, in order of their row pairs. -/
def cycleEdges : Fin 4 → Fin 4 × Fin 4 :=
  ![(0,1), (0,3), (1,2), (2,3)]

/-- Starting ranks on the two rows of each block. -/
def cycleBases : Fin 4 → ℕ × ℕ :=
  ![(0,0), (16,0), (16,0), (16,21)]

/-- The label at a zero-based rank in a shared block. -/
def cycleLabel (edge : Fin 4) (rank : Fin 16) : Fin 69 :=
  ⟨16 * edge.val + rank.val, by omega⟩

/-- The two ranks of a shared label follow the forward and reverse orders within the block. -/
theorem cycleLabel_indices :
    ∀ (edge : Fin 4) (rank : Fin 16),
      let x := cycleLabel edge rank
      let i := (cycleEdges edge).1
      let j := (cycleEdges edge).2
      x ∈ paddedCycleRows i ∧ x ∈ paddedCycleRows j ∧
      (paddedCycleRows i).idxOf x = (cycleBases edge).1 + rank.val ∧
      (paddedCycleRows j).idxOf x = (cycleBases edge).2 + (15 - rank.val) := by
  decide +kernel

private def isPaddedOpposite (i j : Fin 4) (x y : Fin 69) : Prop :=
  paddedCycleGroup x = paddedCycleGroup y ∧ x.val < 64 ∧ y.val < 64 ∧
    (((i, j) = paddedCycleGroup x ∧ x < y) ∨ ((j, i) = paddedCycleGroup x ∧ y < x))

private theorem paddedCycleRows_shared_group :
    ∀ (i j : Fin 4) (x : Fin 69), i ≠ j →
      x ∈ paddedCycleRows i → x ∈ paddedCycleRows j →
      x.val < 64 ∧ (paddedCycleGroup x = if i < j then (i,j) else (j,i)) := by
  decide +kernel

private theorem cycleLabel_group :
    ∀ (e : Fin 4) (t : Fin 16), paddedCycleGroup (cycleLabel e t) = cycleEdges e := by
  decide +kernel

private theorem cycleEdges_injective : Function.Injective cycleEdges := by
  change ∀ (i j : Fin 4), cycleEdges i = cycleEdges j → i = j
  decide +kernel

private theorem cycleLabel_surj (x : Fin 69) (small : x.val < 64) :
    ∃ (e : Fin 4) (t : Fin 16), cycleLabel e t = x := by
  refine ⟨⟨x.val / 16, by omega⟩, ⟨x.val % 16, by omega⟩, Fin.ext ?_⟩
  change 16 * (x.val / 16) + x.val % 16 = x.val
  omega

private theorem cycleBlockOpposition (e : Fin 4) (u v : Fin 16) :
    let i := (cycleEdges e).1
    let j := (cycleEdges e).2
    Before paddedCycleRows i (cycleLabel e u) (cycleLabel e v) ∧
      Before paddedCycleRows j (cycleLabel e v) (cycleLabel e u) ↔ u < v := by
  dsimp only
  obtain ⟨uFirst, uSecond, rankU, revU⟩ := cycleLabel_indices e u
  obtain ⟨vFirst, vSecond, rankV, revV⟩ := cycleLabel_indices e v
  simp only [SourceAudit.BeforeIn, uFirst, uSecond, vFirst, vSecond, rankU, rankV, true_and]
  change (_ ∧ _) ↔ u.val < v.val
  have lu := u.isLt
  have lv := v.isLt
  omega

private theorem paddedCycleRows_exactOpposite (i j : Fin 4) (x y : Fin 69) :
    i ≠ j ∧ Before paddedCycleRows i x y ∧ Before paddedCycleRows j y x ↔
      isPaddedOpposite i j x y := by
  have block (x y : Fin 69) (sx : x.val < 64) (sy : y.val < 64)
      (agrees : paddedCycleGroup x = paddedCycleGroup y) :
      let p := paddedCycleGroup x
      Before paddedCycleRows p.1 x y ∧ Before paddedCycleRows p.2 y x ↔ x < y := by
    obtain ⟨e,u,rfl⟩ := cycleLabel_surj x sx
    obtain ⟨f,v,rfl⟩ := cycleLabel_surj y sy
    rw [cycleLabel_group, cycleLabel_group] at agrees
    have same : e = f := cycleEdges_injective agrees
    subst f
    dsimp only
    have criterion := cycleBlockOpposition e u v
    dsimp only at criterion
    rw [cycleLabel_group, criterion]
    change u.val < v.val ↔ 16 * e.val + u.val < 16 * e.val + v.val
    omega
  constructor
  · rintro ⟨apart, first, second⟩
    obtain ⟨sx, gx⟩ := paddedCycleRows_shared_group i j x apart first.1 second.2.1
    obtain ⟨sy, gy⟩ := paddedCycleRows_shared_group i j y apart first.2.1 second.1
    have agrees := gx.trans gy.symm
    refine ⟨agrees, sx, sy, ?_⟩
    split at gx
    · have exactBlock := block x y sx sy agrees
      dsimp only at exactBlock
      rw [gx] at exactBlock
      exact Or.inl ⟨gx.symm, exactBlock.mp ⟨first, second⟩⟩
    · have exactBlock := block y x sy sx agrees.symm
      dsimp only at exactBlock
      rw [← agrees, gx] at exactBlock
      exact Or.inr ⟨gx.symm, exactBlock.mp ⟨second, first⟩⟩
  · rintro ⟨agrees, sx, sy, direct | reversed⟩
    · obtain ⟨shape, before⟩ := direct
      have exactBlock := block x y sx sy agrees
      dsimp only at exactBlock
      rw [← shape] at exactBlock
      have ordered := paddedCycleGroup_ordered x
      rw [← shape] at ordered
      exact ⟨ordered.ne, exactBlock.mpr before⟩
    · obtain ⟨shape, before⟩ := reversed
      have exactBlock := block y x sy sx agrees.symm
      dsimp only at exactBlock
      rw [← agrees, ← shape] at exactBlock
      have ordered := paddedCycleGroup_ordered x
      rw [← shape] at ordered
      obtain ⟨rev, fwd⟩ := exactBlock.mpr before
      exact ⟨ordered.ne.symm, fwd, rev⟩

theorem paddedCycleRows_nodup : ∀ i, (paddedCycleRows i).Nodup := by
  decide +kernel

theorem paddedCycleRows_mass : (∑ i, (paddedCycleRows i).length) = 133 := by
  decide +kernel

/-- Only the fourth row carries the five extra labels. -/
theorem paddedCycleRows_lengths :
    ∀ (i : Fin 4), (paddedCycleRows i).length = (if i.val = 3 then 37 else 32) := by
  decide +kernel

/-- Every label occurs on at most two rows. -/
theorem paddedCycleRows_degree :
    ∀ (x : Fin 69), (occurrences (fun i => (paddedCycleRows i).toFinset) x).card ≤ 2 := by
  decide +kernel

private def neighbor (i j : Fin 4) : Prop := i + 1 = j ∨ j + 1 = i

private theorem paddedCycleRows_overlap_neighbor :
    ∀ (i j : Fin 4) (x : Fin 69), i ≠ j →
      x ∈ paddedCycleRows i → x ∈ paddedCycleRows j → neighbor i j := by
  unfold neighbor
  decide +kernel

private theorem neighbor_noTriangle :
    ∀ (i j k : Fin 4), neighbor i j → neighbor i k → ¬ neighbor j k := by
  unfold neighbor
  decide +kernel

/-- A three-bridge would require a triangle of pairwise row intersections. -/
theorem paddedCycleRows_noCorner (i : Fin 4) (x y : Fin 69) :
    ¬ ThreeBridgeCornerPairOn paddedCycleRows i x y := by
  rintro ⟨bridge, _⟩
  exact neighbor_noTriangle bridge.river (bridge.arc 0) (bridge.arc 1)
    (paddedCycleRows_overlap_neighbor _ _ (bridge.vertex 0) (bridge.river_ne_arc 0)
      bridge.riverStep.1 (bridge.arcStep 0).1)
    (paddedCycleRows_overlap_neighbor _ _ (bridge.vertex 2) (bridge.river_ne_arc 1)
      bridge.riverStep.2.1 (bridge.arcStep 1).2.1)
    (paddedCycleRows_overlap_neighbor _ _ (bridge.vertex 1)
      (fun same => (by decide : (0 : Fin 2) ≠ 1) (bridge.distinctArcs same))
      (bridge.arcStep 0).2.1 (bridge.arcStep 1).1)


set_option maxRecDepth 65536

theorem paddedCycleRows_longCornerDebit (L span : ℕ) :
    halfSixSignedLongCornerDebit paddedCycleRows L span = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨i,x,y⟩ on
  exact (paddedCycleRows_noCorner i x y (Finset.mem_filter.mp on).2.1).elim

private abbrev CycleCase := Fin 4 × Bool × Fin 16 × Fin 16
private abbrev PaddedCase := Fin 4 × Fin 4 × Fin 69 × Fin 69

def cycleDirections (e : Fin 4) (flip : Bool) : Fin 4 × Fin 4 :=
  if flip then (cycleEdges e).swap else cycleEdges e

def paddedCycleCase : CycleCase → PaddedCase
  | (e, flip, a, b) =>
    let rows := cycleDirections e flip
    let x := cycleLabel e a
    let y := cycleLabel e b
    (rows.1, rows.2, if flip then y else x, if flip then x else y)

private theorem cycleDirections_injective :
    ∀ (e f : Fin 4) (d t : Bool),
      cycleDirections e d = cycleDirections f t → e = f ∧ d = t := by
  decide +kernel

private theorem cycleLabel_rank_injective (e : Fin 4) :
    Function.Injective (cycleLabel e) := by
  intro a b same
  have value := congrArg Fin.val same
  change 16 * e.val + a.val = 16 * e.val + b.val at value
  exact Fin.ext (by omega)

private theorem paddedCycleCase_injective : Function.Injective paddedCycleCase := by
  rintro ⟨e,d,a,b⟩ ⟨f,t,c,h⟩ same
  have directions : cycleDirections e d = cycleDirections f t :=
    Prod.ext (congrArg (fun z : PaddedCase => z.1) same)
      (congrArg (fun z : PaddedCase => z.2.1) same)
  obtain ⟨rfl,rfl⟩ := cycleDirections_injective e f d t directions
  have first := congrArg (fun z : PaddedCase => z.2.2.1) same
  have second := congrArg (fun z : PaddedCase => z.2.2.2) same
  cases d <;> simp only [paddedCycleCase, Bool.false_eq_true, ite_false, ite_true] at first second
  · rw [cycleLabel_rank_injective e first, cycleLabel_rank_injective e second]
  · rw [cycleLabel_rank_injective e first, cycleLabel_rank_injective e second]

private theorem cycleLabel_lt_iff (e : Fin 4) (a b : Fin 16) :
    cycleLabel e a < cycleLabel e b ↔ a < b := by
  change 16 * e.val + a.val < 16 * e.val + b.val ↔ a.val < b.val
  omega

private theorem paddedCycleCase_valid (e : Fin 4) (d : Bool) (a b : Fin 16) (order : a < b) :
    paddedCycleCase (e,d,a,b) ∈ halfSixSignedOppositeCases paddedCycleRows := by
  have four (u : Fin 16) : (cycleLabel e u).val < 64 := by
    change 16 * e.val + u.val < 64
    omega
  have earlier := (cycleLabel_lt_iff e a b).2 order
  simp only [halfSixSignedOppositeCases, mem_filter, mem_univ, true_and]
  cases d <;>
    simp only [paddedCycleCase, cycleDirections, Bool.false_eq_true, ite_false, ite_true, Prod.swap]
  · rw [paddedCycleRows_exactOpposite]
    exact ⟨by simp only [cycleLabel_group], four a, four b, Or.inl ⟨(cycleLabel_group _ _).symm, earlier⟩⟩
  · rw [paddedCycleRows_exactOpposite]
    exact ⟨by simp only [cycleLabel_group], four b, four a, Or.inr ⟨(cycleLabel_group _ _).symm, earlier⟩⟩

private theorem paddedCycleCase_surjective (z : PaddedCase)
    (on : z ∈ halfSixSignedOppositeCases paddedCycleRows) :
    ∃ w : CycleCase, w.2.2.1 < w.2.2.2 ∧ paddedCycleCase w = z := by
  rcases z with ⟨i,j,x,y⟩
  simp only [halfSixSignedOppositeCases, mem_filter, mem_univ, true_and,
    paddedCycleRows_exactOpposite] at on
  obtain ⟨same,sx,sy,dir⟩ := on
  obtain ⟨e,a,rfl⟩ := cycleLabel_surj x sx
  obtain ⟨f,b,rfl⟩ := cycleLabel_surj y sy
  rw [cycleLabel_group, cycleLabel_group] at same
  have eq := cycleEdges_injective same
  subst f
  rcases dir with ⟨rows,rank⟩ | ⟨rows,rank⟩
  · refine ⟨(e,false,a,b), (cycleLabel_lt_iff _ _ _).1 rank, ?_⟩
    rw [cycleLabel_group] at rows
    have first := congrArg Prod.fst rows
    have second := congrArg Prod.snd rows
    dsimp only at first second
    subst i
    subst j
    rfl
  · refine ⟨(e,true,b,a), (cycleLabel_lt_iff _ _ _).1 rank, ?_⟩
    rw [cycleLabel_group] at rows
    have first := congrArg Prod.fst rows
    have second := congrArg Prod.snd rows
    dsimp only at first second
    subst i
    subst j
    rfl

private theorem paddedCycleCases_eq_map :
    halfSixSignedOppositeCases paddedCycleRows =
      (univ.filter (fun w : CycleCase => w.2.2.1 < w.2.2.2)).map
        ⟨paddedCycleCase, paddedCycleCase_injective⟩ := by
  ext z
  constructor
  · intro on
    obtain ⟨w,order,rfl⟩ := paddedCycleCase_surjective z on
    exact mem_map.mpr ⟨w, mem_filter.mpr ⟨mem_univ _,order⟩,rfl⟩
  · intro on
    obtain ⟨⟨e,d,a,b⟩,he,rfl⟩ := mem_map.mp on
    exact paddedCycleCase_valid e d a b (mem_filter.mp he).2

private theorem paddedCycleCase_sum (f : PaddedCase → ℕ) :
    ∑ z ∈ halfSixSignedOppositeCases paddedCycleRows, f z =
      ∑ e : Fin 4, ∑ d : Bool, ∑ a : Fin 16, ∑ b : Fin 16,
        if a < b then f (paddedCycleCase (e,d,a,b)) else 0 := by
  rw [paddedCycleCases_eq_map, sum_map, sum_filter]
  simp only [Fintype.sum_prod_type, Function.Embedding.coeFn_mk]



/-- The reflected rank sum plus one, reduced modulo the width ten. -/
def cycleResidue (o : Fin 4 → Fin 10) (e : Fin 4) : ℕ :=
  ((cycleBases e).1 + (cycleBases e).2 + 16 + (o (cycleEdges e).1).val +
    (o (cycleEdges e).2).val) % 10

/-- An edge can use the source band when the reflected test succeeds
or the band covers the whole row. -/
def cycleEdgeFits (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (T : ℕ) (e : Fin 4) : Prop :=
  (s (cycleEdges e).1 ≠ s (cycleEdges e).2 ∧ (cycleResidue o e + T) % 10 ≤ 2 * T) ∨
    10 ≤ 2 * T

private theorem paddedCycleCase_fit (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (T : ℕ)
    (e : Fin 4) (d : Bool) (a b : Fin 16) :
    halfSixOppositeCaseFitsRowwiseBand paddedCycleRows o s (fun _ => T) (paddedCycleCase (e,d,a,b)) ↔
      cycleEdgeFits o s T e := by
  let i := (cycleEdges e).1
  let j := (cycleEdges e).2
  obtain ⟨_,_,ia,ja⟩ := cycleLabel_indices e a
  obtain ⟨_,_,ib,jb⟩ := cycleLabel_indices e b
  have rankA : (paddedCycleRows i).idxOf (cycleLabel e a) + (paddedCycleRows j).idxOf (cycleLabel e a) =
      (cycleBases e).1 + (cycleBases e).2 + 15 := by
    dsimp only [i,j]
    rw [ia,ja]
    have bound := a.isLt
    omega
  have rankB : (paddedCycleRows i).idxOf (cycleLabel e b) + (paddedCycleRows j).idxOf (cycleLabel e b) =
      (cycleBases e).1 + (cycleBases e).2 + 15 := by
    dsimp only [i,j]
    rw [ib,jb]
    have bound := b.isLt
    omega
  have fits (x y : Fin 69)
      (rx : (paddedCycleRows i).idxOf x + (paddedCycleRows j).idxOf x =
        (cycleBases e).1 + (cycleBases e).2 + 15)
      (ry : (paddedCycleRows i).idxOf y + (paddedCycleRows j).idxOf y =
        (cycleBases e).1 + (cycleBases e).2 + 15) :
      halfSixOppositeCaseFitsBand paddedCycleRows o s T (i,j,x,y) ↔
        s i ≠ s j ∧ (cycleResidue o e + T) % 10 ≤ 2 * T := by
    rw [halfSixOppositeCaseFitsBand_iff_of_equal_rank_sums paddedCycleRows o s T _ _ _ _
      (by decide) (rx.trans ry.symm) (by rw [rx]; omega), rx]
    unfold cycleResidue
    dsimp only [i,j]
    rw [Nat.mod_add_mod]
    have arg : (cycleBases e).1 + (cycleBases e).2 + 15 + (o (cycleEdges e).1).val +
        (o (cycleEdges e).2).val + T + 1 =
        (cycleBases e).1 + (cycleBases e).2 + 16 + (o (cycleEdges e).1).val +
        (o (cycleEdges e).2).val + T := by omega
    rw [arg]
  have fitsRev (x y : Fin 69)
      (rx : (paddedCycleRows i).idxOf x + (paddedCycleRows j).idxOf x =
        (cycleBases e).1 + (cycleBases e).2 + 15)
      (ry : (paddedCycleRows i).idxOf y + (paddedCycleRows j).idxOf y =
        (cycleBases e).1 + (cycleBases e).2 + 15) :
      halfSixOppositeCaseFitsBand paddedCycleRows o s T (j,i,x,y) ↔
        s i ≠ s j ∧ (cycleResidue o e + T) % 10 ≤ 2 * T := by
    rw [halfSixOppositeCaseFitsBand_iff_of_equal_rank_sums paddedCycleRows o s T _ _ _ _
      (by decide) (by omega) (by omega)]
    have arg : (paddedCycleRows j).idxOf x + (paddedCycleRows i).idxOf x + (o j).val + (o i).val + T + 1 =
        (cycleBases e).1 + (cycleBases e).2 + 16 + (o i).val + (o j).val + T := by omega
    rw [arg, cycleResidue, Nat.mod_add_mod, ne_comm]
  cases d
  · exact or_congr (fits _ _ rankA rankB) Iff.rfl
  · exact or_congr (fitsRev _ _ rankB rankA) Iff.rfl

def cycleRankCharge (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (e : Fin 4) (a b : Fin 16) : ℕ :=
  let i := (cycleEdges e).1
  let j := (cycleEdges e).2
  let p := signedComparisonPositiveRanks (o i) (s i) ((cycleBases e).1 + a.val) ((cycleBases e).1 + b.val)
  let q := signedComparisonPositiveRanks (o j) (s j)
    ((cycleBases e).2 + (15 - b.val)) ((cycleBases e).2 + (15 - a.val))
  commonPhaseCrossingOnlyCount 10 p.1 p.2 q.1 q.2

private theorem paddedCycleCase_charge (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (e : Fin 4) (d : Bool) (a b : Fin 16) :
    halfSixSignedOppositePairDebitOn paddedCycleRows o s {paddedCycleCase (e,d,a,b)} =
      cycleRankCharge o s e a b := by
  obtain ⟨_,_,ia,ja⟩ := cycleLabel_indices e a
  obtain ⟨_,_,ib,jb⟩ := cycleLabel_indices e b
  unfold halfSixSignedOppositePairDebitOn
  rw [sum_singleton]
  cases d <;> simp only [paddedCycleCase, cycleDirections, Bool.false_eq_true, ite_false,
    ite_true, Prod.swap, cycleRankCharge, ia, ja, ib, jb]
  apply commonPhaseCrossingOnlyCount_comm_of_equal_clipped_spans (by decide)
  simp only [signedComparisonPositiveRanks_span]
  have ha := a.isLt
  have hb := b.isLt
  congr 1
  omega


/-- The exact directional phase charge for one shared block. -/
def cycleBlockDebit (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (e : Fin 4) : ℕ :=
  ∑ a : Fin 16, ∑ b : Fin 16, if a < b then cycleRankCharge o s e a b else 0

noncomputable def cycleSelectedEdgeDebit (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (source : Fin 4) (Q : Fin 4 → Prop) : ℕ :=
  ∑ e, if ((cycleEdges e).1 = source ∨ (cycleEdges e).2 = source) ∧ Q e
    then cycleBlockDebit o s e else 0

private theorem paddedCycleCase_filtered_sum (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (source : Fin 4) (P : PaddedCase → Prop) (Q : Fin 4 → Prop)
    (corresponds : ∀ e d a b, a < b → (P (paddedCycleCase (e,d,a,b)) ↔ Q e)) :
    (∑ z ∈ (halfSixSignedOppositeCases paddedCycleRows).filter (fun z => z.1 = source ∧ P z),
      halfSixSignedOppositePairDebitOn paddedCycleRows o s {z}) =
      cycleSelectedEdgeDebit o s source Q := by
  rw [sum_filter, paddedCycleCase_sum]
  unfold cycleSelectedEdgeDebit
  apply sum_congr rfl
  intro e _
  have expand (d : Bool) :
      (∑ a : Fin 16, ∑ b : Fin 16, if a < b then
        (if (paddedCycleCase (e,d,a,b)).1 = source ∧ P (paddedCycleCase (e,d,a,b))
          then halfSixSignedOppositePairDebitOn paddedCycleRows o s {paddedCycleCase (e,d,a,b)}
          else 0) else 0) =
        if (cycleDirections e d).1 = source ∧ Q e then cycleBlockDebit o s e else 0 := by
    calc
      _ = ∑ a : Fin 16, ∑ b : Fin 16, if a < b then
          (if (cycleDirections e d).1 = source ∧ Q e then cycleRankCharge o s e a b else 0) else 0 := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        by_cases ordered : a < b
        · rw [ite_eq_left ordered, ite_eq_left ordered, paddedCycleCase_charge]
          have same : ((paddedCycleCase (e,d,a,b)).1 = source ∧ P (paddedCycleCase (e,d,a,b))) ↔
              ((cycleDirections e d).1 = source ∧ Q e) := and_congr_right' (corresponds e d a b ordered)
          exact if_congr same rfl rfl
        · rw [ite_eq_right ordered, ite_eq_right ordered]
      _ = _ := by
        by_cases chosen : (cycleDirections e d).1 = source ∧ Q e <;>
          simp [cycleBlockDebit, chosen]
  simp only [expand, Fintype.sum_bool, cycleDirections, Bool.false_eq_true, ite_false, ite_true,
    Prod.swap]
  have apart : (cycleEdges e).1 ≠ (cycleEdges e).2 := by
    have ordered : ∀ (f : Fin 4), (cycleEdges f).1 ≠ (cycleEdges f).2 := by decide +kernel
    exact ordered e
  by_cases first : (cycleEdges e).1 = source <;> by_cases second : (cycleEdges e).2 = source
  · exact (apart (first.trans second.symm)).elim
  · simp [first,second]
  · simp [first,second]
  · simp [first,second]

/-- Sum the charges of selected cases at one source, when a property
of cases agrees with an edge property on each orientation of the block. -/
theorem paddedCycleCase_charge_sum_of_edge_property
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (source : Fin 4)
    (P : Fin 4 × Fin 4 × Fin 69 × Fin 69 → Prop) (Q : Fin 4 → Prop)
    (forward : ∀ (e : Fin 4) (a b : Fin 16), a < b →
      (P ((cycleEdges e).1, (cycleEdges e).2, cycleLabel e a, cycleLabel e b) ↔ Q e))
    (backward : ∀ (e : Fin 4) (a b : Fin 16), a < b →
      (P ((cycleEdges e).2, (cycleEdges e).1, cycleLabel e b, cycleLabel e a) ↔ Q e)) :
    (∑ z ∈ (halfSixSignedOppositeCases paddedCycleRows).filter (fun z => z.1 = source ∧ P z),
      halfSixSignedOppositePairDebitOn paddedCycleRows o s {z}) =
    cycleSelectedEdgeDebit o s source Q := by
  apply paddedCycleCase_filtered_sum
  intro e d a b ordered
  cases d
  · exact forward e a b ordered
  · exact backward e a b ordered

/-- The optimizer at a source row reduces exactly to a sum of incident
block charges. At the prescribed tolerance, every comparison in a block
has the same eligibility. -/
theorem paddedCycleSourceDebit_eq (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (source : Fin 4) (T : ℕ) :
    halfSixSourceDebitAtTolerance paddedCycleRows o s source T =
      min (min 10 (2 * T) * (paddedCycleRows source).length)
        (cycleSelectedEdgeDebit o s source (cycleEdgeFits o s T)) +
      cycleSelectedEdgeDebit o s source (fun e => ¬ cycleEdgeFits o s T e) := by
  let fit := halfSixOppositeCaseFitsRowwiseBand paddedCycleRows o s (fun _ => T)
  let cases := halfSixSignedOppositeCases paddedCycleRows
  let cost (z : PaddedCase) := halfSixSignedOppositePairDebitOn paddedCycleRows o s {z}
  change min (min 10 (2 * T) * (paddedCycleRows source).length)
    (∑ z ∈ cases.filter (fun z => z.1 = source ∧ fit z), cost z) +
    (∑ z ∈ cases.filter (fun z => z.1 = source ∧ ¬fit z), cost z) = _
  dsimp only [fit, cases, cost]
  rw [paddedCycleCase_filtered_sum o s source _ (cycleEdgeFits o s T) (fun e d a b _ => paddedCycleCase_fit o s T e d a b)]
  apply congrArg (min (min 10 (2 * T) * (paddedCycleRows source).length)
    (cycleSelectedEdgeDebit o s source (cycleEdgeFits o s T)) + ·)
  refine Eq.trans ?_ (paddedCycleCase_filtered_sum o s source (fun z => ¬fit z)
    (fun e => ¬cycleEdgeFits o s T e)
    (fun e d a b _ => not_congr (paddedCycleCase_fit o s T e d a b)))
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_filter, fit]

/-- To verify a property of every opposite comparison, it suffices
to check it on both orientations of the increasing rank pairs of each
shared block. -/
theorem paddedCycleOppositeCases_induction
    (P : Fin 4 × Fin 4 × Fin 69 × Fin 69 → Prop)
    (forward : ∀ (e : Fin 4) (a b : Fin 16), a < b →
      P ((cycleEdges e).1, (cycleEdges e).2, cycleLabel e a, cycleLabel e b))
    (backward : ∀ (e : Fin 4) (a b : Fin 16), a < b →
      P ((cycleEdges e).2, (cycleEdges e).1, cycleLabel e b, cycleLabel e a)) :
    ∀ z ∈ halfSixSignedOppositeCases paddedCycleRows, P z := by
  intro z on
  obtain ⟨⟨e,d,a,b⟩,order,rfl⟩ := paddedCycleCase_surjective z on
  cases d
  · exact forward e a b order
  · exact backward e a b order

/-- Sum directed block charges with an arbitrary selection on rank
pairs. The edge property specialization uses the same census. -/
theorem paddedCycleCase_charge_sum_of_rank_property
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (source : Fin 4)
    (P : Fin 4 × Fin 4 × Fin 69 × Fin 69 → Prop) :
    (∑ z ∈ (halfSixSignedOppositeCases paddedCycleRows).filter (fun z => z.1 = source ∧ P z),
      halfSixSignedOppositePairDebitOn paddedCycleRows o s {z}) =
    ∑ e : Fin 4, ∑ d : Bool, if (cycleDirections e d).1 = source then
      ∑ a : Fin 16, ∑ b : Fin 16, if a < b ∧ P (paddedCycleCase (e,d,a,b))
        then cycleRankCharge o s e a b else 0
    else 0 := by
  rw [sum_filter, paddedCycleCase_sum]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro d _
  by_cases here : (cycleDirections e d).1 = source
  · rw [ite_eq_left here]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have direction : (paddedCycleCase (e,d,a,b)).1 = source := here
    simp only [direction, true_and, paddedCycleCase_charge]
    by_cases ordered : a < b <;> simp [ordered]
  · rw [ite_eq_right here, ← sum_const_zero]
    apply sum_congr rfl
    intro a _
    rw [← sum_const_zero]
    apply sum_congr rfl
    intro b _
    have direction : (paddedCycleCase (e,d,a,b)).1 ≠ source := here
    simp [direction]

end PaddedReflectionCycle

end OnlineReachabilityPreservers
