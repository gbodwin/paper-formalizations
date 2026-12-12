import OnlineReachabilityPreservers.MixedBlockMass

/-! Only synchronized return triangles with a relevant interval matter. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.MixedBlock
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def Safe (rows : Fin p → List (Fin n)) (L : ℕ) (T : Fin p → Finset (Fin n)) : Prop :=
  ∀ ⦃i a c : Fin p⦄ ⦃x y z : Fin n⦄, i ≠ a → i ≠ c → a ≠ c →
    ∀ W, gridWidth L (rows i).length = W → gridWidth L (rows a).length = W →
    gridWidth L (rows c).length = W →
    x ∈ T i → y ∈ T i → x ∈ T a → z ∈ T a → z ∈ T c → y ∈ T c →
    Before rows i y x → Before rows a x z → Before rows c z y →
    (rows i).idxOf y / W ≠ (rows i).idxOf x / W →
    (rows a).idxOf x / W = (rows a).idxOf z / W →
    (rows c).idxOf z / W = (rows c).idxOf y / W →
    (∃ b : Bridge (Before rows) 1, b.UsesReturnInterval i y x) → False

theorem guard (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (ok : Safe rows L T) (A : Finset (Fin p))
    (level : ∀ i ∈ A, gridWidth L (rows i).length = W) :
    HalfBridgeFree (Before (fun j : active rows W A => marked rows W T j.val)) 6 := by
  let J := ↥(active rows W A)
  let parent (j : J) := j.val.fst
  let pieces (j : J) := marked rows W T j.val
  have mono : Monotone parent :=
    (block_parent_mono (fun i => (rows i).toFinset) W).comp (Subtype.mono_coe _)
  have live (j : J) := level (parent j) (mem_filter.mp j.property).2
  have sub (j : J) : (pieces j).Sublist (splitListPaths rows W j.val) := List.filter_sublist
  have step {j x y} (h : Before pieces j x y) : Before rows (parent j) x y :=
    listBefore_of_sublist (paths := fun j : J => rows (parent j)) (ss (parent j))
      ((sub j).trans List.filter_sublist) h
  have sameBlock {j x y} (h : Before pieces j x y) :
      (rows (parent j)).idxOf x / W = (rows (parent j)).idxOf y / W :=
    (mem_marked.mp h.1).2.1.trans (mem_marked.mp h.2.1).2.1.symm
  have disj {i j : J} {x} (ne : i ≠ j) (same : parent i = parent j)
      (l : x ∈ pieces i) (r : x ∈ pieces j) : False :=
    splitListPaths_disjoint (Subtype.val_injective.ne ne) same ((sub i).subset l) ((sub j).subset r)
  refine free.split_list_paths_six_of_no_crossed_two_step_with_three_interval parent mono
    (fun {_ _ _} => step) (fun {_ _ _} => disj) ?_ ?_ ?_
  · intro i j q x y _ diff old back _ _
    exact (listBefore_ne old (one diff old.1 (step back).2.1 old.2.1 (step back).1)).elim
  · intro i j ne same
    rcases contiguousBlocks_separated (Subtype.val_injective.ne ne) same with h|h
    · exact Or.inl fun {_ _} l r => h ((sub i).subset l) ((sub j).subset r)
    · exact Or.inr fun {_ _} l r => h ((sub i).subset l) ((sub j).subset r)
  intro i j a c x y z ne same ia ic ac left right rev first last interval
  refine ok ia ic ac W (live i) (live a) (live c) (mem_marked.mp left).2.2 ?_
    (mem_marked.mp first.1).2.2 (mem_marked.mp first.2.1).2.2
    (mem_marked.mp last.1).2.2 (mem_marked.mp last.2.1).2.2 rev (step first) (step last)
    ?_ (sameBlock first) (sameBlock last) interval
  · rw [same]
    exact (mem_marked.mp right).2.2
  intro eq
  apply splitListPaths_disjoint (Subtype.val_injective.ne ne) same _ ((sub j).subset right)
  exact mem_localPathBlock.mpr ⟨rev.1,eq.trans (mem_marked.mp left).2.1⟩

end OnlineReachabilityPreservers.MixedBlock
