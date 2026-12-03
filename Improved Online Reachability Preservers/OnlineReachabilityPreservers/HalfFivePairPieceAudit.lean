import OnlineReachabilityPreservers.HalfFivePairPieceRepair

/-! A single witness meets four supported path-cut conflicts. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- Two rows with five common vertices in opposite orders, and
twenty-four private singleton rows. The earliest common vertex of
the first row lies in a different piece from the four others. -/
def pairPieceExample (i : Fin 26) : List (Fin 33) :=
  if i = 0 then [0,5,6,7,8,1,2,3,4] else if i = 25 then [4,3,2,1,0]
  else [⟨min (i.val+8) 32,by omega⟩]

private instance {I V : Type*} [DecidableEq V] (paths : I → List V) (i : I) (x y : V) :
    Decidable (Before paths i x y) := by
  unfold BeforeIn
  infer_instance

set_option maxRecDepth 30000 in
private theorem pairPieceExample_step_row (i : Fin 26) (x y : Fin 33)
    (step : Before pairPieceExample i x y) : i = 0 ∨ i = 25 := by
  by_cases atZero : i = 0
  · exact Or.inl atZero
  by_cases atLast : i = 25
  · exact Or.inr atLast
  exfalso
  have hx := step.1
  have hy := step.2.1
  simp [pairPieceExample,atZero,atLast] at hx hy
  exact listBefore_ne step (hx.trans hy.symm)

set_option maxRecDepth 30000 in
private theorem pairPieceExample_no_parallel (x y : Fin 33) :
    ¬(Before pairPieceExample 0 x y ∧ Before pairPieceExample 25 x y) := by
  revert x y
  decide +kernel

theorem pairPieceExample_halfFree (k : ℕ) : HalfBridgeFree (Before pairPieceExample) k := by
  intro d _ b _
  have river := pairPieceExample_step_row _ _ _ b.riverStep
  have arcs (i : Fin (d+1)) := pairPieceExample_step_row _ _ _ (b.arcStep i)
  have uniqueArc (i j : Fin (d+1)) : b.arc i = b.arc j := by
    rcases river with h | h
    · exact ((arcs i).resolve_left (fun eq => b.river_ne_arc i (h.trans eq.symm))).trans
        ((arcs j).resolve_left (fun eq => b.river_ne_arc j (h.trans eq.symm))).symm
    · exact ((arcs i).resolve_right (fun eq => b.river_ne_arc i (h.trans eq.symm))).trans
        ((arcs j).resolve_right (fun eq => b.river_ne_arc j (h.trans eq.symm))).symm
  cases d with
  | zero =>
    have first := b.arcStep 0
    change Before pairPieceExample (b.arc 0) (b.vertex 0) (b.vertex (Fin.last 1)) at first
    rcases river with h | h
    · have other := (arcs 0).resolve_left (fun eq => b.river_ne_arc 0 (h.trans eq.symm))
      exact pairPieceExample_no_parallel _ _ ⟨h ▸ b.riverStep,other ▸ first⟩
    · have other := (arcs 0).resolve_right (fun eq => b.river_ne_arc 0 (h.trans eq.symm))
      exact pairPieceExample_no_parallel _ _ ⟨other ▸ first,h ▸ b.riverStep⟩
  | succ d =>
    let j : Fin (d+1+1) := ⟨1,by omega⟩
    have same := congrArg Fin.val (b.distinctArcs (uniqueArc 0 j))
    change (0 : ℕ) = 1 at same
    omega

private abbrev Copies := ListVertexBlockIndex pairPieceExample 4
private abbrev Pieces := ListBlockIndex (splitListVertices pairPieceExample 4) 5

private def examplePieces : Finset Pieces :=
  univ.filter fun j => j.fst ≠ 24 ∧ (listRegularizedPaths pairPieceExample 4 5 j).length > 0

private def exampleSelection (a b : Fin 26) : Finset (ℕ × ℕ) :=
  if a = 0 ∧ b = 25 then {(1,0)} else ∅

private theorem exampleSelection_matching (a b : Fin 26) : PiecePairMatching (exampleSelection a b) := by
  unfold exampleSelection
  split
  · intro x y on other
    simp only [mem_singleton.mp on, mem_singleton.mp other, iff_self]
  · intro _ _ on _
    exact (notMem_empty _ on).elim

set_option maxRecDepth 30000 in
private theorem exampleReferences :
    (∑ i, (pairPieceExample i).length) = 38 ∧
      (univ : Finset Copies).card = 33 ∧ examplePieces.card = 26 ∧
      Function.Injective pairPieceExample ∧ ∀ i, (pairPieceExample i).Nodup ∧ pairPieceExample i ≠ [] := by
  decide +kernel

private def exampleWitness : Pieces × Copies :=
  (⟨0,⟨0,by decide +kernel⟩⟩,⟨0,⟨0,by decide +kernel⟩⟩)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem exampleThreshold : degreePairThresholdDeletion pairPieceExample 4 (fun _ _ => 0) = ∅ := by
  decide +kernel

private noncomputable def exampleSupport : Finset (Pieces × Copies) :=
  degreeFirstRectangleIncidences pairPieceExample 4 5 univ examplePieces

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem pairPieceExample_one_deletion :
    piecePairDeletions exampleSupport exampleSelection = {exampleWitness} := by
  decide +kernel

set_option maxRecDepth 30000 in
private theorem exampleSupport_card : exampleSupport.card = 37 := by
  decide +kernel

/-- A rectangle at the actual original widths has one path-cut deletion. -/
theorem pairPieceExample_frozen_cleaning :
    ∃ v ≤ 33, ∃ q ≤ 26, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ 38 ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ 38 ∧ frozenListCaps 33 26 38 clean := by
  obtain ⟨mass,vertices,pieces,distinct,valid⟩ := exampleReferences
  have dense : 33 ≤ ∑ i, (pairPieceExample i).length := by omega
  have result := regularization_literal_frozen_half_five_of_pair_piece_repair distinct
    (fun i => ⟨(valid i).2,(valid i).1⟩) (pairPieceExample_halfFree 5) (by decide) (by decide) dense
    (fun _ _ => 0) exampleSelection (fun a b _ => exampleSelection_matching a b)
  dsimp only at result
  rw [mass] at result
  apply result
  change ∃ A : Finset Copies, A.card ≤ 33 ∧ ∃ B : Finset Pieces, B.card ≤ 26 ∧ _
  refine ⟨univ,vertices.le,examplePieces,pieces.le,?_⟩
  change 0+0 < ((exampleSupport.filter fun c => (c.1.fst,c.2) ∉
    degreePairThresholdDeletion pairPieceExample 4 (fun _ _ => 0)) \
      piecePairDeletions (exampleSupport.filter fun c => (c.1.fst,c.2) ∉
        degreePairThresholdDeletion pairPieceExample 4 (fun _ _ => 0)) exampleSelection).card
  have same : (exampleSupport.filter fun c => (c.1.fst,c.2) ∉
      degreePairThresholdDeletion pairPieceExample 4 (fun _ _ => 0)) = exampleSupport := by
    simp [exampleThreshold]
  rw [same,pairPieceExample_one_deletion]
  have subset : {exampleWitness} ⊆ exampleSupport := singleton_subset_iff.mpr (by decide +kernel)
  rw [card_sdiff_of_subset subset,exampleSupport_card]
  decide +kernel


private def pairPieceExampleEnd (c : Fin 4) : Copies :=
  ⟨⟨c.val+1,by omega⟩,⟨0,by fin_cases c <;> decide +kernel⟩⟩

private def pairPieceExampleLater : Pieces := ⟨25,⟨0,by decide +kernel⟩⟩

private def pairPieceExampleEarlier : Pieces := ⟨0,⟨1,by decide +kernel⟩⟩

private theorem exampleSupport_intro {j : Pieces} {x : Copies}
    (on : x ∈ listRegularizedPaths pairPieceExample 4 5 j) (keep : j.fst ≠ 24) :
    (j,x) ∈ exampleSupport :=
  mem_filter.mpr ⟨mem_pieceIncidences.mpr ⟨mem_univ _,on⟩,
    mem_filter.mpr ⟨mem_univ _,keep,List.length_pos_iff.mpr (List.ne_nil_of_mem on)⟩,mem_univ _⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem pairPieceExample_edge (c : Fin 4) :
    SupportedDegreeFirstConflict pairPieceExample 4 5 exampleSupport
      (pairPieceExampleEarlier,pairPieceExampleEnd c) (pairPieceExampleLater,pairPieceExampleEnd c) := by
  have left : pairPieceExampleEnd c ∈ listRegularizedPaths pairPieceExample 4 5 pairPieceExampleEarlier := by
    fin_cases c <;> decide +kernel
  have right : pairPieceExampleEnd c ∈ listRegularizedPaths pairPieceExample 4 5 pairPieceExampleLater := by
    fin_cases c <;> decide +kernel
  refine ⟨exampleSupport_intro left (by decide),exampleSupport_intro right (by decide),
    (show (0 : Fin 26) < 25 by decide),exampleWitness.2,exampleWitness.1,pairPieceExampleLater,rfl,rfl,
    exampleSupport_intro (by decide +kernel) (by decide),
    exampleSupport_intro (by decide +kernel) (by decide),?_,?_,Or.inr ⟨rfl,Or.inl
      ⟨(show exampleWitness.1 ≠ pairPieceExampleEarlier by decide +kernel),?_⟩⟩⟩
  all_goals fin_cases c <;> decide +kernel

/-- Hitting the endpoints of the supported path-cut comparisons costs
four incidences in this rectangle. The chosen matching instead
removes the shared witness of all four comparisons. -/
theorem pairPieceExample_endpoint_cover_lower_bound
    (cover : Finset (Pieces × Copies))
    (hits : ∀ ⦃a b⦄, SupportedDegreeFirstConflict pairPieceExample 4 5 exampleSupport a b →
      a ∈ cover ∨ b ∈ cover) : 4 ≤ cover.card := by
  let chooseEnd (c : Fin 4) : Pieces × Copies :=
    if (pairPieceExampleEarlier,pairPieceExampleEnd c) ∈ cover then
      (pairPieceExampleEarlier,pairPieceExampleEnd c) else (pairPieceExampleLater,pairPieceExampleEnd c)
  have lands (c : Fin 4) : chooseEnd c ∈ cover := by
    unfold chooseEnd
    split
    · assumption
    · rename_i earlier
      exact (hits (pairPieceExample_edge c)).resolve_left earlier
  have projects (c : Fin 4) : (chooseEnd c).2.fst.val = c.val+1 := by
    unfold chooseEnd
    split <;> rfl
  have injective : Function.Injective chooseEnd := by
    intro a b same
    have labels := congrArg (fun c : Pieces × Copies => c.2.fst.val) same
    rw [projects,projects] at labels
    exact Fin.ext (by omega)
  have count : (univ : Finset (Fin 4)).card ≤ cover.card :=
    card_le_card_of_injOn chooseEnd (fun c _ => lands c) injective.injOn
  simpa using count

end OnlineReachabilityPreservers.SourceAudit
