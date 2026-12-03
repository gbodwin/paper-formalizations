import OnlineReachabilityPreservers.FullSevenSequentialRepair

/-! Match retained pieces across pairs of rows to avoid one-step returns. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

variable {I J V : Type*} [DecidableEq V]

/-- On the common retained vertices of two original rows, their
partitions into pieces agree. -/
def SharedRowPiecesMatching (pieces : J → List V) (parent : J → I) : Prop :=
  ∀ ⦃i j a b : J⦄ ⦃x y : V⦄, parent i = parent j → parent a = parent b →
    parent i ≠ parent a → x ≠ y →
    x ∈ pieces i → y ∈ pieces j → x ∈ pieces a → y ∈ pieces b → (i = j ↔ a = b)

/-- The one-step safety test says precisely that an opposite comparison
in one piece cannot have its endpoints in different pieces on the other row. -/
theorem noCrossedParentReturnUpTo_one_iff_mirror
    {paths : I → List V} {pieces : J → List V} {parent : J → I} :
    NoCrossedParentReturnUpTo paths pieces parent 1 ↔
      (∀ ⦃i j a : J⦄ ⦃x y : V⦄, parent i = parent j → parent i ≠ parent a →
        Before paths (parent i) x y → Before pieces a y x → x ∈ pieces i → y ∈ pieces j → i = j) := by
  constructor
  · intro none i j a x y same other earlier reverse left right
    by_contra apart
    refine none (d := 1) (fun eq => apart eq.symm) same.symm le_rfl ![y,x] ![a] ?_ ?_ right left (same ▸ earlier) ?_
    · intro t
      fin_cases t
      exact same ▸ other
    · intro s t _
      exact Subsingleton.elim s t
    · intro t
      fin_cases t
      exact reverse
  · intro mirror i j d apart same small v arc different _ left right reverse forward
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact listBefore_ne reverse (congrArg v (Fin.ext rfl))
    · exact apart.symm (mirror same.symm (same ▸ different 0) (same ▸ reverse) (forward 0) right left)

/-- For full-two-free original rows, shared vertices are reversed on their
two parents. Consequently, absence of opposite cuts is exactly matching
of occupied piece pairs on every row pair. -/
theorem noCrossedParentReturnUpTo_one_iff_shared_pieces_matching [LinearOrder I]
    {paths : I → List V} {pieces : J → List V} {parent : J → I}
    (free : BridgeFree (Before paths) 2)
    (onParent : ∀ ⦃i x⦄, x ∈ pieces i → x ∈ paths (parent i))
    (steps : ∀ ⦃i x y⦄, Before pieces i x y → Before paths (parent i) x y) :
    NoCrossedParentReturnUpTo paths pieces parent 1 ↔ SharedRowPiecesMatching pieces parent := by
  rw [noCrossedParentReturnUpTo_one_iff_mirror]
  constructor
  · intro mirror i j a b x y ij ab parentApart diff xi yj xa yb
    have uncut {i j a : J} {x y : V} (same : parent i = parent j) (other : parent i ≠ parent a)
        (left : x ∈ pieces i) (right : y ∈ pieces j) (sharedX : x ∈ pieces a) (sharedY : y ∈ pieces a)
        (apart : x ≠ y) : i = j := by
      rcases listBefore_total sharedX sharedY apart with before | after
      · rcases listBefore_total (onParent left) (same.symm ▸ onParent right) apart with parallel | reverse
        · exact False.elim (no_parallel_list_steps free.halfFree (by decide) other parallel (steps before))
        · exact (mirror same.symm (same ▸ other) (same ▸ reverse) before right left).symm
      · rcases listBefore_total (onParent left) (same.symm ▸ onParent right) apart with reverse | parallel
        · exact mirror same other reverse after left right
        · exact False.elim (no_parallel_list_steps free.halfFree (by decide) other parallel (steps after))
    exact ⟨fun h => uncut ab parentApart.symm xa yb xi (h ▸ yj) diff,
      fun h => uncut ij parentApart xi yj xa (h.symm ▸ yb) diff⟩
  · intro matching i j a x y same other original reverse left right
    exact (matching same rfl other (listBefore_ne original) left right reverse.2.1 reverse.1).mpr rfl

/-- The matching characterization applies directly to the pieces
remaining after a mask on the standard consecutive split. -/
theorem noCrossedParentReturnUpTo_one_iff_shared_pieces_matching_after_erasure {n p : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : BridgeFree (Before paths) 2) (width : ℕ)
    (deleted : Finset (ListBlockIndex paths width × Fin n)) :
    let kept := erasePieceIncidences (splitListPaths paths width) deleted
    NoCrossedParentReturnUpTo paths kept Sigma.fst 1 ↔ SharedRowPiecesMatching kept Sigma.fst := by
  refine noCrossedParentReturnUpTo_one_iff_shared_pieces_matching free ?_ ?_
  · intro i x on
    exact (mem_localPathBlock.mp (mem_erasePieceIncidences.mp on).1).1
  · intro i x y step
    exact splitPath_step simple (listBefore_of_sublist
      (List.filter_sublist.nodup (simple i.fst)) (erasePieceIncidences_sublist _ _ _) step)

end OnlineReachabilityPreservers
