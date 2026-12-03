import OnlineReachabilityPreservers.HalfFiveGreedyPieceChoices

/-! A three-cell board at the original widths separates the two cover tests. -/

namespace OnlineReachabilityPreservers.SourceAudit

open Finset
open scoped Sigma.Lex

local notation "Before" => SourceAudit.BeforeIn

/-- The three shared labels occupy cells (0,1), (1,1), and (1,0)
in earlier row order. The other rows are private singletons. -/
def greedyPieceExample (i : Fin 19) : List (Fin 30) :=
  if i = 0 then [0,3,4,5,6,7,1,2] else if i = 18 then [2,8,9,10,11,12,1,0]
  else [⟨min (i.val+12) 29,by omega⟩]

private instance {I V : Type*} [DecidableEq V] (rows : I → List V) (i : I) (x y : V) :
    Decidable (Before rows i x y) := by
  unfold BeforeIn
  infer_instance

private theorem realComparison {i x y} (step : Before greedyPieceExample i x y) :
    i = 0 ∨ i = 18 := by
  by_cases atFirst : i = 0
  · exact Or.inl atFirst
  by_cases atLast : i = 18
  · exact Or.inr atLast
  exfalso
  have hx := step.1
  have hy := step.2.1
  simp [greedyPieceExample,atFirst,atLast] at hx hy
  exact listBefore_ne step (hx.trans hy.symm)

set_option maxRecDepth 30000 in
private theorem no_parallel (x y : Fin 30) :
    ¬(Before greedyPieceExample 0 x y ∧ Before greedyPieceExample 18 x y) := by
  revert x y
  decide +kernel

theorem greedyPieceExample_fullFree (k : ℕ) : BridgeFree (Before greedyPieceExample) k := by
  intro d _
  constructor
  intro b
  have river := realComparison b.riverStep
  have allArcs (i : Fin (d+1)) := realComparison (b.arcStep i)
  have uniqueArc (i j : Fin (d+1)) : b.arc i = b.arc j := by
    rcases river with h | h
    · exact ((allArcs i).resolve_left (fun eq => b.river_ne_arc i (h.trans eq.symm))).trans
        ((allArcs j).resolve_left (fun eq => b.river_ne_arc j (h.trans eq.symm))).symm
    · exact ((allArcs i).resolve_right (fun eq => b.river_ne_arc i (h.trans eq.symm))).trans
        ((allArcs j).resolve_right (fun eq => b.river_ne_arc j (h.trans eq.symm))).symm
  cases d with
  | zero =>
    have first := b.arcStep 0
    change Before greedyPieceExample (b.arc 0) (b.vertex 0) (b.vertex (Fin.last 1)) at first
    rcases river with h | h
    · have other := (allArcs 0).resolve_left (fun eq => b.river_ne_arc 0 (h.trans eq.symm))
      exact no_parallel _ _ ⟨h ▸ b.riverStep,other ▸ first⟩
    · have other := (allArcs 0).resolve_right (fun eq => b.river_ne_arc 0 (h.trans eq.symm))
      exact no_parallel _ _ ⟨other ▸ first,h ▸ b.riverStep⟩
  | succ d =>
    let i : Fin (d+1+1) := ⟨1,by omega⟩
    have equal := congrArg Fin.val (b.distinctArcs (uniqueArc 0 i))
    change (0 : ℕ) = 1 at equal
    omega

private abbrev Copies := ListVertexBlockIndex greedyPieceExample 4
private abbrev Pieces := ListBlockIndex (splitListVertices greedyPieceExample 4) 6
private def raw := listRegularizedPaths greedyPieceExample 4 6
private noncomputable def all : Finset (Pieces × Copies) := pieceIncidences raw univ

set_option maxRecDepth 30000 in
theorem greedyPieceExample_reference :
    (∑ i, (greedyPieceExample i).length) = 33 ∧
    (4*33/30 : ℕ) = 4 ∧ (4*33/19 : ℕ) = 6 ∧
    Function.Injective greedyPieceExample ∧ ∀ i, (greedyPieceExample i).Nodup ∧ greedyPieceExample i ≠ [] := by
  decide +kernel

private def earlyPiece : Pieces := ⟨0,⟨0,by decide +kernel⟩⟩
private def highPiece : Pieces := ⟨0,⟨1,by decide +kernel⟩⟩
private def laterPiece : Pieces := ⟨18,⟨0,by decide +kernel⟩⟩
private def lastPiece : Pieces := ⟨18,⟨1,by decide +kernel⟩⟩

private def labelX : Copies := ⟨0,⟨0,by decide +kernel⟩⟩
private def labelY : Copies := ⟨1,⟨0,by decide +kernel⟩⟩
private def labelZ : Copies := ⟨2,⟨0,by decide +kernel⟩⟩

private def chosen (_ _ : Fin 19) : Finset (ℕ × ℕ) := {(0,1),(1,0)}

private theorem choice_matching (a b : Fin 19) : PiecePairMatching (chosen a b) := by
  intro u v hu hv
  have left : u = (0,1) ∨ u = (1,0) := by simpa [chosen] using hu
  have right : v = (0,1) ∨ v = (1,0) := by simpa [chosen] using hv
  rcases left with rfl | rfl <;> rcases right with rfl | rfl <;> decide

set_option maxRecDepth 30000 in
private theorem block_zero (v : Copies) : v.snd.val = 0 := by
  revert v
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
private theorem only_rejected (a b : Pieces) (v : Copies)
    (left : v ∈ raw a) (right : v ∈ raw b) (order : a.fst < b.fst)
    (outside : degreeFirstPairCell greedyPieceExample 4 6 a.fst b.fst v ∉ chosen a.fst b.fst) :
    (a,v) = (highPiece,labelY) := by
  revert a b v
  decide +kernel

/-- One deletion clears the constraints after selecting the first
cell and the last cell. -/
theorem greedyPieceExample_selected_cover :
    ∀ ⦃a b⦄, SelectedDegreeFirstConflict all chosen a b →
      a ∈ ({(highPiece,labelY)} : Finset (Pieces × Copies)) ∨ b ∈ ({(highPiece,labelY)} : Finset (Pieces × Copies)) := by
  rintro ⟨a,v⟩ ⟨b,w⟩ (⟨h,ne⟩ | ⟨left,right,rows,equal,rejected⟩)
  · exfalso
    rcases h.2.2.2 with ⟨_,q,r,_,_,_,_,_,_,⟨_,different⟩ | ⟨same,_⟩⟩
    · exact different ((block_zero v).trans (block_zero w).symm)
    · exact ne same
  · change v = w at equal
    subst w
    exact Or.inl (mem_singleton.mpr (only_rejected a b v (mem_pieceIncidences.mp left).2
      (mem_pieceIncidences.mp right).2 rows rejected))

theorem greedyPieceExample_clears_supported_conflicts :
    ∀ ⦃a b⦄, ¬ SupportedDegreeFirstConflict greedyPieceExample 4 6 (all \ {(highPiece,labelY)}) a b :=
  no_supportedDegreeFirstConflict_after_selected_piece_cover (support := all) Subset.rfl chosen
    (fun a b _ => choice_matching a b) (fun {_ _} edge => greedyPieceExample_selected_cover edge)

private theorem rawOn {j v} (on : v ∈ raw j) : (j,v) ∈ all :=
  mem_pieceIncidences.mpr ⟨mem_univ _,on⟩

set_option maxRecDepth 30000 in
private theorem oldY :
    SupportedDegreeFirstConflict greedyPieceExample 4 6 all (highPiece,labelY) (lastPiece,labelY) := by
  refine ⟨rawOn (by decide +kernel),rawOn (by decide +kernel),(show (0 : Fin 19) < 18 by decide),
    labelX,earlyPiece,lastPiece,rfl,rfl,rawOn (by decide +kernel),rawOn (by decide +kernel),?_,?_,
    Or.inr ⟨rfl,Or.inl ⟨?_,?_⟩⟩⟩
  all_goals decide +kernel

set_option maxRecDepth 30000 in
private theorem oldZ :
    SupportedDegreeFirstConflict greedyPieceExample 4 6 all (highPiece,labelZ) (laterPiece,labelZ) := by
  refine ⟨rawOn (by decide +kernel),rawOn (by decide +kernel),(show (0 : Fin 19) < 18 by decide),
    labelY,highPiece,lastPiece,rfl,rfl,rawOn (by decide +kernel),rawOn (by decide +kernel),?_,?_,
    Or.inr ⟨rfl,Or.inr ⟨?_,?_⟩⟩⟩
  all_goals decide +kernel

/-- Covering the endpoints of every original supported conflict
requires two deletions on this same support. -/
theorem greedyPieceExample_old_endpoint_cover_lower_bound
    (cover : Finset (Pieces × Copies))
    (hits : ∀ ⦃a b⦄, SupportedDegreeFirstConflict greedyPieceExample 4 6 all a b →
      a ∈ cover ∨ b ∈ cover) : 2 ≤ cover.card := by
  let F := ({(highPiece,labelY),(lastPiece,labelY)} : Finset (Pieces × Copies))
  let G := ({(highPiece,labelZ),(laterPiece,labelZ)} : Finset (Pieces × Copies))
  have first : (F ∩ cover).Nonempty := by
    rcases hits oldY with h | h
    · exact ⟨_,mem_inter.mpr ⟨by simp [F],h⟩⟩
    · exact ⟨_,mem_inter.mpr ⟨by simp [F],h⟩⟩
  have last : (G ∩ cover).Nonempty := by
    rcases hits oldZ with h | h
    · exact ⟨_,mem_inter.mpr ⟨by simp [G],h⟩⟩
    · exact ⟨_,mem_inter.mpr ⟨by simp [G],h⟩⟩
  have apart : Disjoint (F ∩ cover) (G ∩ cover) :=
    (show Disjoint F G by decide +kernel).mono inter_subset_left inter_subset_left
  have inside : (F ∩ cover) ∪ (G ∩ cover) ⊆ cover := union_subset inter_subset_right inter_subset_right
  have total := card_le_card inside
  rw [card_union_of_disjoint apart] at total
  have firstPos := card_pos.mpr first
  have lastPos := card_pos.mpr last
  omega

end OnlineReachabilityPreservers.SourceAudit
