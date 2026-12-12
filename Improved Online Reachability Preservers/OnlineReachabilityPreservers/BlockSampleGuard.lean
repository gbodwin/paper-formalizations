import OnlineReachabilityPreservers.BlockSampleReturns

/-! Bridge exclusion for sampled contiguous pieces. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BlockSample
local notation "Before" => SourceAudit.BeforeIn
variable {I J V C : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder V]

private theorem six {paths : I → List V} {pieces : J → List V} (parent : J → I)
    (mono : Monotone parent)
    (steps : ∀ {i x y}, Before pieces i x y → Before paths (parent i) x y)
    (disjoint : ∀ {i j x}, i ≠ j → parent i = parent j → x ∈ pieces i → x ∈ pieces j → False)
    (separated : ∀ {i j}, i ≠ j → parent i = parent j →
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) x y) ∨
      (∀ {x y}, x ∈ pieces i → y ∈ pieces j → Before paths (parent i) y x))
    (safe : NoCrossedParentReturnUpTo paths pieces parent 2)
    (free : HalfBridgeFree (Before paths) 6) : HalfBridgeFree (Before pieces) 6 := by
  have mirror {i j q : J} {x y : V} (same : parent i = parent j) (other : parent i ≠ parent q)
      (forward : Before paths (parent i) x y) (back : Before pieces q y x)
      (left : x ∈ pieces i) (right : y ∈ pieces j) : i = j := by
    by_contra apart
    refine safe (d := 1) (fun equal => apart equal.symm) same.symm (by omega) ![y,x] ![q] ?_ ?_ right left (same ▸ forward) ?_
    · intro t
      fin_cases t
      exact same ▸ other
    · intro a b _
      exact Subsingleton.elim _ _
    · intro t
      fin_cases t
      exact back
  have noTwo : NoCrossedTwoStepReturn paths pieces parent := by
    intro i j a c x y z apart same otherA otherC different left right back first last
    refine safe (d := 2) apart same (by omega) ![x,z,y] ![a,c] ?_ ?_ left right back ?_
    · intro t
      fin_cases t
      · exact otherA
      · exact otherC
    · intro u v equal
      fin_cases u <;> fin_cases v <;> simp_all
    · intro t
      fin_cases t
      · exact first
      · exact last
  exact free.split_list_paths_six_of_no_crossed_two_step parent mono steps disjoint
    (fun {_ _ _ _ _} => mirror) separated noTwo

def radius (half : Bool) (k : ℕ) := if half then 2 else k-5

theorem sampled_guard [DecidableEq C] {paths : I → List V} {W k : ℕ} {half : Bool}
    {key : ListBlockIndex paths W → C} {bad : ListBlockIndex paths W × V → Finset C}
    (ss : ∀ i, (paths i).Nodup) (free : localOrderAdmissible half k paths)
    (mode : if half then k=6 else 7≤k)
    (hits : Charges paths (splitListPaths paths W) Sigma.fst (radius half k) key bad)
    (S : Finset C) :
    localOrderAdmissible half k (masked (splitListPaths paths W) key bad S) := by
  let pieces := masked (splitListPaths paths W) key bad S
  let parent : ListBlockIndex paths W → I := Sigma.fst
  have safe := masked_safe (pieces := splitListPaths paths W) (fun i => List.filter_sublist.nodup (ss i.fst)) hits S
  have steps {i x y} (h : Before pieces i x y) : Before paths (parent i) x y :=
    listBefore_of_sublist (paths := fun j : ListBlockIndex paths W => paths j.fst)
      (ss i.fst) (List.filter_sublist.trans List.filter_sublist) h
  have disj {i j x} (ne : i ≠ j) (same : parent i = parent j)
      (l : x ∈ pieces i) (r : x ∈ pieces j) : False :=
    splitListPaths_disjoint ne same (mem_masked.mp l).1 (mem_masked.mp r).1
  cases half
  · exact fullBridgeFree_of_short_parent_returns parent (pieces := pieces)
      (fun {_ _ _} => steps) (fun {_ _ _} => disj) safe free mode
  change k=6 at mode
  subst k
  refine six parent (pieces := pieces) (block_parent_mono (fun i => (paths i).toFinset) W)
    (fun {_ _ _} => steps) (fun {_ _ _} => disj) ?_ safe free
  intro i j ne same
  rcases contiguousBlocks_separated ne same with h|h
  · exact Or.inl fun {_ _} l r => h (mem_masked.mp l).1 (mem_masked.mp r).1
  · exact Or.inr fun {_ _} l r => h (mem_masked.mp l).1 (mem_masked.mp r).1

end OnlineReachabilityPreservers.BlockSample
