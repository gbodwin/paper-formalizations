import OnlineReachabilityPreservers.FullMarkedExactQuarterOutput
import OnlineReachabilityPreservers.HalfSixRankBandRepair

/-! Fit rank-band repairs to the original budgets with caps measured
against the final witness's own averages. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- At the quarter-support widths, deleting at most a sixteenth leaves
three sixteenths of the mass after peeling at those widths. -/
theorem regularization_list_output_average_quarter_of_width_sublists
    {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]
    {n p k : ℕ} {half : Bool} (rows : I → List V) (simple : ∀ i, (rows i).Nodup)
    {kept : ListBlockIndex (splitListVertices rows (2*(∑ i, (rows i).length)/n))
        (2*(∑ i, (rows i).length)/p) → List (ListVertexBlockIndex rows (2*(∑ i, (rows i).length)/n))}
    (sub : ∀ i, (kept i).Sublist (listRegularizedPaths rows (2*(∑ i, (rows i).length)/n)
      (2*(∑ i, (rows i).length)/p) i))
    (allowed : localOrderAdmissible half k kept)
    (hn : 0 < n) (hp : 0 < p) (vertices : Fintype.card V ≤ n/4) (indices : Fintype.card I ≤ p/4)
    (dense : 2*n ≤ ∑ i, (rows i).length) (long : 2*p ≤ ∑ i, (rows i).length)
    (retained : 15*(∑ i, (rows i).length) ≤ 16*(∑ i, (kept i).length)) :
    let m := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      3*m ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  let m := ∑ i, (rows i).length
  let D := 2*m/n
  let L := 2*m/p
  let W := ListVertexBlockIndex rows D
  let J := ListBlockIndex (splitListVertices rows D) L
  let raw := listRegularizedPaths rows D L
  obtain ⟨wideD,vBudget,vLoss⟩ := standardQuarterBinBudget hn dense
  obtain ⟨wideL,iBudget,iLoss⟩ := standardQuarterBinBudget hp long
  have posD : 0 < D := (show 4 ≤ D from wideD).trans_lt' (by decide)
  have posL : 0 < L := (show 4 ≤ L from wideL).trans_lt' (by decide)
  obtain ⟨countV,countI⟩ := regularization_list_counts rows simple posD posL
  have vSize : Fintype.card W ≤ n/4 + m/D := countV.trans (Nat.add_le_add_right vertices _)
  have iSize : Fintype.card J ≤ p/4 + m/L := countI.trans (Nat.add_le_add_right indices _)
  have vChargeNat : 2*D*Fintype.card W ≤ 3*m := (Nat.mul_le_mul_left (2*D) vSize).trans vLoss
  have iChargeNat : 2*L*Fintype.card J ≤ 3*m := (Nat.mul_le_mul_left (2*L) iSize).trans iLoss
  have vCharge : 2*(D:ℝ)*Fintype.card W ≤ 3*(m:ℝ) := by exact_mod_cast vChargeNat
  have iCharge : 2*(L:ℝ)*Fintype.card J ≤ 3*(m:ℝ) := by exact_mod_cast iChargeNat
  obtain ⟨mass,length,degree⟩ := regularization_list_mass_caps rows simple D L posD posL
  have keptSimple (i : J) : (kept i).Nodup := (sub i).nodup (listRegularizedPaths_simple rows simple D L i)
  have shorter (i : J) : (kept i).length ≤ (raw i).length := (sub i).length_le
  have keptDegree (v : W) : (occurrences (fun i => (kept i).toFinset) v).card ≤ D := by
    refine (Finset.card_le_card ?_).trans (degree v)
    intro i on
    have present : v ∈ kept i :=
      List.mem_toFinset.mp ((mem_occurrences (marks := fun j => (kept j).toFinset)).mp on)
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub i).subset present))
  obtain ⟨v,vFit,q,qFit,clean,cleanSimple,cleanAllowed,charge,upper,caps⟩ :=
    regularization_list_output_average_peel_charge_after_caps kept keptSimple allowed
      (vSize.trans vBudget) (iSize.trans iBudget) (fun i => (shorter i).trans (length i)) keptDegree
  have retainedReal : 15*(m:ℝ) ≤ 16*((∑ i, (kept i).length : ℕ):ℝ) := by exact_mod_cast retained
  refine ⟨v,vFit,q,qFit,clean,cleanSimple,cleanAllowed,?_,?_,caps⟩
  · exact_mod_cast (show 3*(m:ℝ) ≤ 16*((∑ i, (clean i).length : ℕ):ℝ) by
      linarith only [vCharge,iCharge,retainedReal,charge])
  · exact upper.trans ((sum_le_sum fun i _ => shorter i).trans_eq mass)

/-- One repaired quarter suffices for the witness's own averages. Its
mass may be lower than the mass guaranteed by choosing a heaviest quarter. -/
theorem regularization_list_output_average_of_some_repaired_quarter
    {n p k M : ℕ} {half : Bool} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (repair : 392*max n p < M → ∃ (A : Finset (Fin n)) (B : Finset (Fin p)),
      A.card ≤ n/4 ∧ B.card ≤ p/4 ∧
      let quarter := restrictListPaths rows A B
      let m := ∑ i : B, (quarter i).length
      M ≤ 73*m ∧
      let D := 2*m/n
      let L := 2*m/p
      ∃ kept : ListBlockIndex (splitListVertices quarter D) L → List (ListVertexBlockIndex quarter D),
        (∀ i, (kept i).Sublist (listRegularizedPaths quarter D L i)) ∧
        localOrderAdmissible half k kept ∧ 15*m ≤ 16*(∑ i, (kept i).length)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 392*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  by_cases low : M ≤ 392*max n p
  · exact regularization_list_output_average_of_linear_mass half hn hp dense long low
  obtain ⟨A,B,aFit,bFit,lower,kept,sub,allowed,keep⟩ := repair (lt_of_not_ge low)
  let quarter := restrictListPaths rows A B
  let m := ∑ i : B, (quarter i).length
  change M ≤ 73*m at lower
  have large : 392*max n p < M := lt_of_not_ge low
  have denseQuarter : 2*n ≤ m := by have bound := le_max_left n p; omega
  have longQuarter : 2*p ≤ m := by have bound := le_max_right n p; omega
  obtain ⟨v,vFit,q,qFit,clean,cleanSimple,legal,mass,cap,caps⟩ :=
    regularization_list_output_average_quarter_of_width_sublists quarter
      (fun j => restrictListPath_nodup (simple j.val) A) sub allowed hn hp
      (by simpa only [Fintype.card_coe] using aFit) (by simpa only [Fintype.card_coe] using bFit)
      denseQuarter longQuarter keep
  exact ⟨v,vFit,q,qFit,clean,cleanSimple,legal,by omega,
    cap.trans ((restrictListPaths_total_length_le rows simple A B).trans upper),caps⟩

/-- Unique intersections exclude a crossed one-step return entirely. -/
private theorem crossedWidthReturnSpanLE_one_of_unique {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] {rows : I → List V}
    (simple : ∀ i, (rows i).Nodup)
    (unique : ∀ {i j x y}, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (width span : ℕ) : CrossedWidthReturnSpanLE rows width 1 span := by
  intro i j d _ _ short v a other _ _ _ close along
  interval_cases d
  · exact Nat.le_add_right _ _
  · have comeBack : Before rows (a 0).fst (v 0) (v (Fin.last 1)) :=
      listBefore_of_sublist (paths := fun j : ListBlockIndex rows width => rows j.fst)
        (simple _) List.filter_sublist (along 0)
    exact (listBefore_ne close (unique (other 0) close.1 comeBack.2.1 close.2.1 comeBack.1)).elim

/-- In the dense case, a quarter of the opposite-pruned input with
enough mass passes the terminal and return span tests at its own widths. -/
def HalfSixRankBandQuarters {n p : ℕ} (rows : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (rows i).length
  let pruned := removeOppositeIntersections rows
  392*max n p < M → ∃ (A : Finset (Fin n)) (B : Finset (Fin p)),
    A.card ≤ n/4 ∧ B.card ≤ p/4 ∧
    let quarter := restrictListPaths pruned A B
    let m := ∑ i : B, (quarter i).length
    M ≤ 73*m ∧
    let D := 2*m/n
    let L := 2*m/p
    ∃ degreeSpan pathSpan, 32*degreeSpan ≤ D ∧ 32*pathSpan ≤ L ∧
      ShortCopiedReturnDegreeSpanLE quarter D 3 degreeSpan ∧
      CrossedTwoStepIntervalRankSpanLE (splitListVertices quarter D) L pathSpan

/-- In the dense case, a quarter may pass either the copied-return test
or the test just on surviving terminal patterns at its own widths. -/
def HalfSixFocusedRankBandQuarters {n p : ℕ} (rows : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (rows i).length
  let pruned := removeOppositeIntersections rows
  392*max n p < M → ∃ (A : Finset (Fin n)) (B : Finset (Fin p)),
    A.card ≤ n/4 ∧ B.card ≤ p/4 ∧
    let quarter := restrictListPaths pruned A B
    let m := ∑ i : B, (quarter i).length
    M ≤ 73*m ∧
    let D := 2*m/n
    let L := 2*m/p
    ∃ degreeSpan pathSpan, 32*degreeSpan ≤ D ∧ 32*pathSpan ≤ L ∧
      (ShortCopiedReturnDegreeSpanLE quarter D 3 degreeSpan ∨
        SurvivingHalfSixTerminalRankSpanLE quarter D degreeSpan) ∧
      CrossedTwoStepIntervalRankSpanLE (splitListVertices quarter D) L pathSpan

private theorem HalfSixRankBandQuarters.toFocused {n p : ℕ} {rows : Fin p → List (Fin n)}
    (room : HalfSixRankBandQuarters rows) : HalfSixFocusedRankBandQuarters rows := by
  intro high
  obtain ⟨A,B,aFit,bFit,lower,degreeSpan,pathSpan,degreeWidth,pathWidth,terminals,interval⟩ := room high
  exact ⟨A,B,aFit,bFit,lower,degreeSpan,pathSpan,degreeWidth,pathWidth,Or.inl terminals,interval⟩

/-- With both span tests on the dense exact quarters, half-six cleaning
keeps the original budgets and attains the caps at the witness's own averages. -/
theorem regularization_list_output_average_half_six_of_focused_rank_band_quarters {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (room : HalfSixFocusedRankBandQuarters rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 392*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let pruned := removeOppositeIntersections rows
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist rows i).nodup (simple i)
  have prunedUpper : (∑ i, (pruned i).length) ≤ M :=
    sum_le_sum (fun i _ => (removeOppositeIntersections_sublist rows i).length_le)
  apply regularization_list_output_average_of_some_repaired_quarter (half := true) (k := 6)
    pruned prunedSimple hn hp dense long prunedUpper
  intro high
  obtain ⟨A,B,aFit,bFit,lower,degreeSpan,pathSpan,degreeWidth,pathWidth,terminals,interval⟩ := room high
  let quarter := restrictListPaths pruned A B
  let m := ∑ i : B, (quarter i).length
  let D := 2*m/n
  let L := 2*m/p
  have enoughD : n ≤ 2*m := by
    change M ≤ 73*m at lower
    have cap := le_max_left n p
    omega
  have enoughL : p ≤ 2*m := by
    change M ≤ 73*m at lower
    have cap := le_max_right n p
    omega
  have posD : 0 < D := Nat.div_pos enoughD hn
  have posL : 0 < L := Nat.div_pos enoughL hp
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (prunedSimple i.val) A
  have quarterFree : HalfBridgeFree (Before quarter) 6 :=
    restrictListPaths_halfFree prunedSimple (removeOppositeIntersections_halfFree simple free) A B
  have quarterUnique {i j x y} (apart : i ≠ j) (xi : x ∈ quarter i) (xj : x ∈ quarter j)
      (yi : y ∈ quarter i) (yj : y ∈ quarter j) : x = y :=
    restrictListPaths_unique (fun diff a b c d =>
      removeOppositeIntersections_unique simple free (by decide) diff a b c d) A B apart xi xj yi yj
  have opposite : CrossedWidthReturnSpanLE (splitListVertices quarter D) L 1 pathSpan :=
    crossedWidthReturnSpanLE_one_of_unique (fun i => splitListVertices_simple quarter D i (quarterSimple i))
      (fun {_ _ _ _} => splitListVertices_unique quarterSimple (fun {_ _ _ _} => quarterUnique)) L pathSpan
  have repaired : HalfBridgeFree (Before (twoRankBandPieces quarter D L degreeSpan pathSpan)) 6 := by
    rcases terminals with returns | focused
    · exact halfBridgeFree_six_twoRankBandPieces quarterSimple quarterFree posD posL returns opposite interval
    · exact halfBridgeFree_six_twoRankBandPieces_of_terminal_spans quarterSimple quarterFree
        (fun {_ _ _ _} => quarterUnique) posD posL focused opposite interval
  exact ⟨A,B,aFit,bFit,lower,twoRankBandPieces quarter D L degreeSpan pathSpan,
    twoRankBandPieces_sublist quarter D L degreeSpan pathSpan, repaired,
    twoRankBandPieces_mass quarterSimple posD posL degreeWidth pathWidth⟩

/-- With both span tests on the dense exact quarters, half-six cleaning
keeps the original budgets and attains the caps at the witness's own averages. -/
theorem regularization_list_output_average_half_six_of_rank_band_quarters {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (room : HalfSixRankBandQuarters rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ 392*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_half_six_of_focused_rank_band_quarters rows simple free
    room.toFocused hn hp dense long

/-- A right band spanning at most a sixteenth of its width leaves at
least fifteen sixteenths of the mass of the original rows. -/
theorem rightRankBandPieces_mass {I V : Type*}
    [LinearOrder I] [Fintype I] [LinearOrder V] [Fintype V]
    (rows : I → List V) (simple : ∀ i, (rows i).Nodup)
    {width span : ℕ} (small : 16*span ≤ width) :
    15*(∑ i, (rows i).length) ≤ 16*(∑ j,
      (erasePieceIncidences (splitListPaths rows width) (widthBoundaryIncidences rows width span) j).length) := by
  let raw := splitListPaths rows width
  let removed := widthBoundaryIncidences rows width span
  let M := ∑ i, (rows i).length
  have budget : 16*removed.card ≤ M := widthBoundaryIncidences_scaled_mass rows simple small
  have rawSimple (j : ListBlockIndex rows width) : (raw j).Nodup :=
    List.filter_sublist.nodup (simple j.fst)
  have account := erasePieceIncidences_mass_add_loss rawSimple univ removed
  rw [splitListPaths_size rows simple width] at account
  have loss : (pieceIncidences raw univ ∩ removed).card ≤ removed.card := card_le_card inter_subset_right
  change 15*M ≤ 16*(∑ j, (erasePieceIncidences raw removed j).length)
  change (∑ j, (erasePieceIncidences raw removed j).length) + (pieceIncidences raw univ ∩ removed).card = M at account
  omega

/-- In the dense case, the crossed returns are short at the widths of
one sufficiently heavy quarter of the opposite-pruned input. -/
def FullRankBandQuarters {n p : ℕ} (rows : Fin p → List (Fin n)) (k : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  let pruned := removeOppositeIntersections rows
  392*max n p < M → ∃ (A : Finset (Fin n)) (B : Finset (Fin p)),
    A.card ≤ n/4 ∧ B.card ≤ p/4 ∧
    let quarter := restrictListPaths pruned A B
    let m := ∑ i : B, (quarter i).length
    M ≤ 73*m ∧
    let D := 2*m/n
    let L := 2*m/p
    ∃ span, 16*span ≤ L ∧ CrossedWidthReturnSpanLE (splitListVertices quarter D) L (k-5) span

/-- The capped width pieces with repaired returns give output-average
cleaning at any full cutoff from seven. -/
theorem regularization_list_output_average_full_of_rank_band_quarters {n p k : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (large : 7 ≤ k) (room : FullRankBandQuarters rows k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ 392*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let pruned := removeOppositeIntersections rows
  have prunedSimple (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist rows i).nodup (simple i)
  have prunedUpper : (∑ i, (pruned i).length) ≤ M :=
    sum_le_sum (fun i _ => (removeOppositeIntersections_sublist rows i).length_le)
  apply regularization_list_output_average_of_some_repaired_quarter (half := false) (k := k)
    pruned prunedSimple hn hp dense long prunedUpper
  intro high
  obtain ⟨A,B,aFit,bFit,lower,span,sufficient,returns⟩ := room high
  let quarter := restrictListPaths pruned A B
  let m := ∑ i : B, (quarter i).length
  let D := 2*m/n
  let L := 2*m/p
  let copies := splitListVertices quarter D
  let raw := listRegularizedPaths quarter D L
  have enoughL : p ≤ 2*m := by
    change M ≤ 73*m at lower
    have cap := le_max_right n p
    omega
  have posL : 0 < L := Nat.div_pos enoughL hp
  have quarterSimple (i : B) : (quarter i).Nodup := restrictListPath_nodup (prunedSimple i.val) A
  have quarterFree : BridgeFree (Before quarter) k :=
    restrictListPaths_fullFree prunedSimple (removeOppositeIntersections_fullFree simple free) A B
  have copyFree : BridgeFree (Before copies) k :=
    quarterFree.split_list_vertices_any (·.fst) (fun {i _ _} step => splitListVertices_step (quarterSimple i) step)
  have copySimple (i : B) : (copies i).Nodup := splitListVertices_simple quarter D i (quarterSimple i)
  let bands := widthBoundaryIncidences copies L span
  let kept := erasePieceIncidences raw bands
  have keepFree : BridgeFree (Before kept) k :=
    fullBridgeFree_after_crossed_parent_return_erasure (parents := copies) (pieces := raw) Sigma.fst
      (fun i => List.filter_sublist.nodup (copySimple i.fst))
      (fun {i _ _} step => listBefore_of_sublist
        (paths := fun j : ListBlockIndex copies L => copies j.fst) (copySimple i.fst) List.filter_sublist step)
      (fun {_ _ _} => splitListPaths_disjoint) copyFree large bands
      (widthBoundaryIncidences_covers_short_span copies posL returns)
  have copyMass : (∑ i, (copies i).length) = m :=
    sum_congr rfl (fun i _ => splitListVertices_length quarter D i)
  have keepMass := rightRankBandPieces_mass copies copySimple sufficient
  rw [copyMass] at keepMass
  exact ⟨A,B,aFit,bFit,lower,kept,erasePieceIncidences_sublist raw bands,keepFree,keepMass⟩

/-- The focused quarter test also applies to the literal family of
distinct nonempty paths. -/
theorem regularization_literal_output_average_half_six_of_focused_rank_band_quarters {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (room : HalfSixFocusedRankBandQuarters rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 7056*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,inj,nonempty,simple,allowed,keep,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed (half := true) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (regularization_list_output_average_half_six_of_focused_rank_band_quarters rows
        (fun i => (valid i).2) free room hn hp dense)
  exact ⟨v,vFit,q,qFit,clean,inj,fun i => ⟨nonempty i,simple i⟩,allowed,keep,upper,caps⟩

/-- A feasible literal half-six family admits a distinct nonempty witness
under the same quarter rank tests. -/
theorem regularization_literal_output_average_half_six_of_rank_band_quarters {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (room : HalfSixRankBandQuarters rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ 7056*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_literal_output_average_half_six_of_focused_rank_band_quarters rows distinct valid free
    room.toFocused hn hp dense

/-- The full-cutoff quarter test also gives distinct nonempty rows
from a feasible literal family. -/
theorem regularization_literal_output_average_full_of_rank_band_quarters {n p k : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup)
    (free : BridgeFree (Before rows) k) (large : 7 ≤ k) (room : FullRankBandQuarters rows k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) k ∧ M ≤ 7056*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,inj,nonempty,simple,allowed,keep,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed (half := false) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by omega) hn hp dense
      (regularization_list_output_average_full_of_rank_band_quarters rows
        (fun i => (valid i).2) free large room hn hp dense)
  exact ⟨v,vFit,q,qFit,clean,inj,fun i => ⟨nonempty i,simple i⟩,allowed,keep,upper,caps⟩

end OnlineReachabilityPreservers
