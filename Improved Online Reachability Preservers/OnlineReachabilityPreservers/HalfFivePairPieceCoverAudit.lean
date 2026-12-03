import OnlineReachabilityPreservers.HalfFivePairPieceCover

/-! One later-row deletion can replace two earlier-row deletions at the original widths. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- The two short rows share different targets with one later row.
All other rows are private singletons. -/
def eitherRowCoverExample (i : Fin 15) : List (Fin 18) :=
  if i = 0 then [0,1] else if i = 1 then [0,2] else if i = 14 then [1,2,3,4,5,0]
  else [⟨min (i.val+4) 17,by omega⟩]

private def activeRow (i : Fin 3) : Fin 15 := ![0,1,14] i

private instance {I V : Type*} [DecidableEq V] (rows : I → List V) (i : I) (x y : V) :
    Decidable (Before rows i x y) := by
  unfold BeforeIn
  infer_instance

private theorem active_only {i x y} (h : Before eitherRowCoverExample i x y) :
    ∃ j, activeRow j = i := by
  by_cases first : i = 0
  · exact ⟨0,first.symm⟩
  by_cases second : i = 1
  · exact ⟨1,second.symm⟩
  by_cases last : i = 14
  · exact ⟨2,last.symm⟩
  exfalso
  have hx := h.1
  have hy := h.2.1
  simp [eitherRowCoverExample,first,second,last] at hx hy
  exact listBefore_ne h (hx.trans hy.symm)

set_option maxRecDepth 30000 in
private theorem no_two {a r : Fin 3} {x y : Fin 18}
    (earlier : activeRow a < activeRow r)
    (step : Before eitherRowCoverExample (activeRow a) x y)
    (river : Before eitherRowCoverExample (activeRow r) x y) : False := by
  revert a r x y
  decide +kernel

set_option maxRecDepth 30000 in
private theorem no_three {a b r : Fin 3} {x y z : Fin 18}
    (earlier : activeRow b < activeRow r) (distinct : activeRow a ≠ activeRow b)
    (separate : activeRow r ≠ activeRow a)
    (step : Before eitherRowCoverExample (activeRow a) x y)
    (next : Before eitherRowCoverExample (activeRow b) y z)
    (river : Before eitherRowCoverExample (activeRow r) x z) : False := by
  revert a b r x y z
  decide +kernel

theorem eitherRowCoverExample_halfFree (k : ℕ) : HalfBridgeFree (Before eitherRowCoverExample) k := by
  intro d _ b earlier
  let row : Fin (d+2) → Fin 15 := Fin.cases b.river b.arc
  have inj : Function.Injective row := by
    intro i j
    refine Fin.cases (fun iEq => Fin.cases (fun _ => rfl) (fun j same => ?_) j iEq)
      (fun i iEq => Fin.cases (fun same => ?_) (fun j same => ?_) j iEq) i
    · exact (b.river_ne_arc j same).elim
    · exact (b.river_ne_arc i same.symm).elim
    · exact congrArg Fin.succ (b.distinctArcs same)
  have lands (i : Fin (d+2)) : row i ∈ ({0,1,14} : Finset (Fin 15)) := by
    have active : ∃ j, activeRow j = row i :=
      Fin.cases (active_only b.riverStep) (fun t => active_only (b.arcStep t)) i
    obtain ⟨j,eq⟩ := active
    rw [← eq]
    fin_cases j <;> decide
  have count := card_le_card_of_injOn row (t := ({0,1,14} : Finset (Fin 15)))
    (fun i (_ : i ∈ univ) => lands i) inj.injOn
  have bound : d+2 ≤ 3 := by simpa only [card_univ,Fintype.card_fin,show ({0,1,14} : Finset (Fin 15)).card = 3 by decide] using count
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · obtain ⟨a,ha⟩ := active_only (b.arcStep 0)
    obtain ⟨r,hr⟩ := active_only b.riverStep
    change b.arc 0 < b.river at earlier
    have step := b.arcStep 0
    change Before eitherRowCoverExample (b.arc 0) (b.vertex 0) (b.vertex (Fin.last 1)) at step
    exact no_two (ha.symm ▸ hr.symm ▸ earlier) (ha.symm ▸ step) (hr.symm ▸ b.riverStep)
  · obtain ⟨a,ha⟩ := active_only (b.arcStep 0)
    obtain ⟨c,hc⟩ := active_only (b.arcStep 1)
    obtain ⟨r,hr⟩ := active_only b.riverStep
    change b.arc 1 < b.river at earlier
    have separate : b.arc 0 ≠ b.arc 1 := b.distinctArcs.ne (by decide : (0 : Fin 2) ≠ 1)
    have first := b.arcStep 0
    have second := b.arcStep 1
    change Before eitherRowCoverExample (b.arc 0) (b.vertex 0) (b.vertex 1) at first
    change Before eitherRowCoverExample (b.arc 1) (b.vertex 1) (b.vertex (Fin.last 2)) at second
    exact no_three (hc.symm ▸ hr.symm ▸ earlier) (ha.symm ▸ hc.symm ▸ separate)
      (hr.symm ▸ ha.symm ▸ b.river_ne_arc 0) (ha.symm ▸ first) (hc.symm ▸ second) (hr.symm ▸ b.riverStep)

/-- A full three-bridge uses the final row as its last arc. -/
theorem eitherRowCoverExample_not_fullFree : ¬ BridgeFree (Before eitherRowCoverExample) 3 := by
  intro free
  have bridge : Bridge (Before eitherRowCoverExample) 1 :=
    threeListBridge (a := 0) (b := 14) (r := 1) (x := 0) (y := 1) (z := 2)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (free (by decide)).false bridge

private abbrev Copies := ListVertexBlockIndex eitherRowCoverExample 4
private abbrev Pieces := ListBlockIndex (splitListVertices eitherRowCoverExample 4) 5

private def fittingPieces : Finset Pieces :=
  univ.filter fun j => j.fst ≠ 13 ∧ (listRegularizedPaths eitherRowCoverExample 4 5 j).length > 0

private noncomputable def fittingSupport : Finset (Pieces × Copies) :=
  degreeFirstRectangleIncidences eitherRowCoverExample 4 5 univ fittingPieces

private def fixtureChoice (_ _ : Fin 15) : Finset (ℕ × ℕ) := {(0,0)}

private theorem fixtureChoice_matching (a b : Fin 15) : PiecePairMatching (fixtureChoice a b) := by
  intro x y on other
  simp only [mem_singleton.mp on,mem_singleton.mp other,iff_self]

private def lastOccurrence : Pieces × Copies :=
  (⟨14,⟨1,by decide +kernel⟩⟩,⟨0,⟨0,by decide +kernel⟩⟩)

private theorem fittingSupport_valid :
    fittingSupport ⊆ pieceIncidences (listRegularizedPaths eitherRowCoverExample 4 5) univ :=
  filter_subset _ _

set_option maxRecDepth 30000 in
private theorem nonzero_piece_only (j : Pieces) (v : Copies) (piece : j.snd.val ≠ 0)
    (on : v ∈ listRegularizedPaths eitherRowCoverExample 4 5 j) : (j,v) = lastOccurrence := by
  revert j v
  decide +kernel

private theorem lastOccurrence_covers (a b : Pieces × Copies)
    (edge : OppositeUnmatchedPieceCopy fittingSupport fixtureChoice a b) :
    a ∈ ({lastOccurrence} : Finset (Pieces × Copies)) ∨ b ∈ ({lastOccurrence} : Finset (Pieces × Copies)) := by
  obtain ⟨ax,bx,arrives,same,reject⟩ := edge
  have rawA := (mem_pieceIncidences.mp (fittingSupport_valid ax)).2
  have rawB := (mem_pieceIncidences.mp (fittingSupport_valid bx)).2
  have left : a.1.snd.val = 0 := by
    by_contra nonzero
    have equal := nonzero_piece_only a.1 a.2 nonzero rawA
    have parent := congrArg (fun c : Pieces × Copies => c.1.fst.val) equal
    change a.1.fst.val = 14 at parent
    have upper := b.1.fst.isLt
    change a.1.fst.val < b.1.fst.val at arrives
    omega
  have right : b.1.snd.val ≠ 0 := by
    intro zero
    exact reject (mem_singleton.mpr (Prod.ext
      ((mem_localPathBlock.mp rawA).2.trans left)
      ((same.symm ▸ (mem_localPathBlock.mp rawB).2).trans zero)))
  exact Or.inr (mem_singleton.mpr (nonzero_piece_only b.1 b.2 right rawB))

/-- One deletion on the later row resolves all incompatible piece pairs. -/
theorem eitherRowCoverExample_matching_after_one :
    DegreeFirstPairCellMatching eitherRowCoverExample 4 5 (fittingSupport \ {lastOccurrence}) :=
  degreeFirstPairCellMatching_after_cover_unmatched_piece_copies fittingSupport_valid fixtureChoice
    (fun a b _ => fixtureChoice_matching a b) lastOccurrence_covers

private def firstPiece : Pieces := ⟨0,⟨0,by decide +kernel⟩⟩
private def secondPiece : Pieces := ⟨1,⟨0,by decide +kernel⟩⟩
private def lastPiece : Pieces := ⟨14,⟨0,by decide +kernel⟩⟩
private def shared : Copies := lastOccurrence.2
private def targetA : Copies := ⟨1,⟨0,by decide +kernel⟩⟩
private def targetB : Copies := ⟨2,⟨0,by decide +kernel⟩⟩

/-- Any deletion confined to the earlier rows costs two incidences,
even when the piece matchings can be chosen jointly. -/
theorem eitherRowCoverExample_earlier_deletions_need_two
    (removed : Finset (Pieces × Copies)) (keepsLast : ∀ c ∈ removed, c.1.fst ≠ 14)
    (matching : DegreeFirstPairCellMatching eitherRowCoverExample 4 5 (fittingSupport \ removed)) :
    2 ≤ removed.card := by
  let kept := fittingSupport \ removed
  have lastAlive {v : Copies} (on : (lastPiece,v) ∈ fittingSupport) :
      (lastPiece,v) ∈ kept := mem_sdiff.mpr ⟨on,fun hit => keepsLast _ hit rfl⟩
  have sharedAlive : lastOccurrence ∈ kept := mem_sdiff.mpr
    ⟨by decide +kernel,fun hit => keepsLast _ hit rfl⟩
  have one {j : Pieces} {v : Copies} (arrives : j.fst < (14 : Fin 15))
      (jShared : (j,shared) ∈ fittingSupport) (jTarget : (j,v) ∈ fittingSupport)
      (lastTarget : (lastPiece,v) ∈ fittingSupport) :
      ∃ c ∈ removed, c.1 = j := by
    by_contra! both
    have jSharedKept : (j,shared) ∈ kept := mem_sdiff.mpr ⟨jShared,fun hit => both _ hit rfl⟩
    have jTargetKept : (j,v) ∈ kept := mem_sdiff.mpr ⟨jTarget,fun hit => both _ hit rfl⟩
    have same := (matching arrives jSharedKept sharedAlive jTargetKept (lastAlive lastTarget) rfl rfl).mp rfl
    exact (show lastOccurrence.1 ≠ lastPiece by decide +kernel) same
  obtain ⟨a,ha,ra⟩ := one (j := firstPiece) (v := targetA) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨b,hb,rb⟩ := one (j := secondPiece) (v := targetB) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ne : a ≠ b := by
    intro same
    exact (show firstPiece ≠ secondPiece by decide +kernel) (ra.symm.trans ((congrArg Prod.fst same).trans rb))
  have sub : ({a,b} : Finset (Pieces × Copies)) ⊆ removed :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  simpa [ne] using card_le_card sub


set_option maxRecDepth 30000 in
/-- The example uses the widths from the original averages and a
rectangle fitting both budgets. Its unedited rectangle has 21 incidences. -/
theorem eitherRowCoverExample_reference :
    (∑ i, (eitherRowCoverExample i).length) = 22 ∧
    (4*22/18 : ℕ) = 4 ∧ (4*22/15 : ℕ) = 5 ∧
    (univ : Finset Copies).card = 18 ∧ fittingPieces.card = 15 ∧ fittingSupport.card = 21 ∧
    Function.Injective eitherRowCoverExample ∧ ∀ i, (eitherRowCoverExample i).Nodup ∧ eitherRowCoverExample i ≠ [] := by
  decide +kernel

/-- At the same rectangle, the exact minimum allowing either row is one. -/
theorem eitherRowCoverExample_deletion_optimal
    (removed : Finset (Pieces × Copies))
    (matching : DegreeFirstPairCellMatching eitherRowCoverExample 4 5 (fittingSupport \ removed)) :
    1 ≤ removed.card := by
  by_contra! small
  have empty : removed = ∅ := card_eq_zero.mp (by omega)
  subst removed
  have needed := eitherRowCoverExample_earlier_deletions_need_two ∅ (fun _ on => (notMem_empty _ on).elim) matching
  simp at needed


end OnlineReachabilityPreservers.SourceAudit
