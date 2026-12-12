import OnlineReachabilityPreservers.DiamondParity

/-! Block parity prevents every crossed triangle after removing long returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p L W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem diamond_guard (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (pos : 0 < W)
    (close : ∀ ⦃i a c x y z⦄, i ≠ a → i ≠ c → a ≠ c →
      x ∈ T i → y ∈ T i → x ∈ T a → z ∈ T a → z ∈ T c → y ∈ T c →
      Before rows i y x → Before rows a x z → Before rows c z y →
      (rows i).idxOf y < (rows i).idxOf x ∧ (rows i).idxOf x < (rows i).idxOf y+W ∧
      (rows i).idxOf y/W%2 = (rows i).idxOf x/W%2) :
    HalfBridgeFree (Before (marked rows W T)) 6 := by
  let J := ListBlockIndex rows W
  let parent (j : J) := j.fst
  let pieces (j : J) := marked rows W T j
  have mono : Monotone parent := block_parent_mono (fun i => (rows i).toFinset) W
  have sub (j : J) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have step {j x y} (h : Before pieces j x y) : Before rows (parent j) x y :=
    listBefore_of_sublist (paths := fun j : J => rows (parent j)) (ss (parent j))
      ((sub j).trans List.filter_sublist) h
  have disj {i j : J} {x} (ne : i ≠ j) (same : parent i = parent j)
      (l : x ∈ pieces i) (r : x ∈ pieces j) : False :=
    splitListPaths_disjoint ne same ((sub i).subset l) ((sub j).subset r)
  refine free.split_list_paths_six_of_no_crossed_two_step parent mono
    (fun {_ _ _} => step) (fun {_ _ _} => disj) ?_ ?_ ?_
  · intro i j q x y _ diff old back _ _
    exact (listBefore_ne old (one diff old.1 (step back).2.1 old.2.1 (step back).1)).elim
  · intro i j ne same
    rcases contiguousBlocks_separated ne same with h|h
    · exact Or.inl fun {_ _} l r => h ((sub i).subset l) ((sub j).subset r)
    · exact Or.inr fun {_ _} l r => h ((sub i).subset l) ((sub j).subset r)
  intro i j a c x y z ne same ia ic ac left right rev first last
  have on : y ∈ T (parent i) := by
    rw [same]
    exact (mem_marked.mp right).2.2
  obtain ⟨lt,near,par⟩ := close ia ic ac (mem_marked.mp left).2.2 on
    (mem_marked.mp first.1).2.2 (mem_marked.mp first.2.1).2.2
    (mem_marked.mp last.1).2.2 (mem_marked.mp last.2.1).2.2 rev (step first) (step last)
  apply splitListPaths_disjoint ne same _ ((sub j).subset right)
  exact mem_localPathBlock.mpr ⟨rev.1,(parity_close pos lt near par).trans (mem_marked.mp left).2.1⟩

end OnlineReachabilityPreservers.Detour
