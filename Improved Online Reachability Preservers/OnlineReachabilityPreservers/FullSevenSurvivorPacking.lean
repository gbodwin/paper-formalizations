import OnlineReachabilityPreservers.FullSevenSurvivorCuts

/-! Synchronize cuts on the input rows, then distribute surviving labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [Fintype I] [DecidableEq V]
    {paths kept : I → List V}

def survivorPiece (kept : I → List V) (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) (j : PackedBlockIndex cuts) : List V :=
  (kept j.fst).filter fun x => decide (packedPathBlock indexes cuts j.fst x = j.snd.val)

theorem survivorPiece_sum (simple : ∀ i, (kept i).Nodup)
    (sub : ∀ i, (kept i).Sublist (paths i)) (indexes : PackedPathRanks paths)
    (cuts : Finset (PackedBoundary paths)) :
    (∑ j : PackedBlockIndex cuts, (survivorPiece kept indexes cuts j).length) =
      ∑ i, (kept i).length := by
  change (∑ j : (Σ i : I, Fin ((cuts.filter fun p => p.fst = i).card + 1)),
    (survivorPiece kept indexes cuts j).length) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl ?_
  intro i _
  let width := (cuts.filter fun p => p.fst = i).card + 1
  let block := packedPathBlock indexes cuts i
  let row := kept i
  have covers : ∀ x ∈ row.toFinset, block x ∈ range width := by
    intro x hx
    exact mem_range.mpr (packedPathBlock_bound indexes cuts ((sub i).subset (List.mem_toFinset.mp hx)))
  have count := card_eq_sum_card_fiberwise (s := row.toFinset) (t := range width) (f := block) covers
  have same (q : ℕ) : (row.toFinset.filter (fun x => block x = q)).card =
      (row.filter (fun x => decide (block x = q))).length := by
    rw [← List.toFinset_card_of_nodup (List.filter_sublist.nodup (simple i))]
    congr 1
    ext x
    simp [mem_filter, row]
  calc
    _ = ∑ q ∈ range width, (row.filter (fun x => decide (block x = q))).length :=
      Fin.sum_univ_eq_sum_range _ _
    _ = row.toFinset.card := by
      rw [count]
      exact sum_congr rfl fun q _ => (same q).symm
    _ = _ := List.toFinset_card_of_nodup (simple i)

/-- Short rows cost no initial boundaries. Only the mass on the
long rows enters the count, including when cuts are mirrored. -/
theorem survivor_packing_long (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (kept i).Sublist (paths i)) (free : BridgeFree (Before paths) 7)
    (center : OriginalCenter paths kept) (indexes : PackedPathRanks paths)
    {L : ℕ} (pos : 0 < L) :
    ∃ cuts : Finset (PackedBoundary paths), cuts.card ≤ 2*((∑ i ∈ univ.filter (fun i => L ≤ (kept i).length), (kept i).length)/L) ∧
      BridgeFree (Before (survivorPiece kept indexes cuts)) 7 ∧
      ∀ j, (survivorPiece kept indexes cuts j).length ≤ L := by
  classical
  let rank (i : I) (x : (kept i).toFinset) :=
    indexes.rank i ⟨x.val,(sub i).subset (List.mem_toFinset.mp x.property)⟩
  have inj (i) : Function.Injective (rank i) := by
    intro x y h
    exact Subtype.ext (congrArg (fun v : {v : V // v ∈ paths i} => v.val) ((indexes.rank i).injective h))
  let S (i : I) := univ.image (rank i)
  have size (i) : (S i).card = (kept i).length := by
    unfold S
    rw [card_image_of_injective _ (inj i),card_univ,Fintype.card_coe,
      List.toFinset_card_of_nodup ((sub i).nodup (simple i))]
  let active (i : I) := if L ≤ (kept i).length then S i else ∅
  have eq (i) : (active i).card = if L ≤ (kept i).length then (kept i).length else 0 := by
    unfold active
    split <;> simp [size]
  obtain ⟨selected,bound,cap⟩ := selected_rank_cuts (fun i => (paths i).length) active pos
  let cuts := synchronizedCuts selected (oppositeCutPartner indexes)
  simp only [eq,← sum_filter] at bound
  refine ⟨cuts,(synchronizedCuts_card ..).trans (Nat.mul_le_mul_left 2 bound),?_,?_⟩
  · exact packedPathPiece_fullFree_seven_of_original_center simple indexes free sub center
      selected (survivorPiece kept indexes cuts) (fun j => (sub j.fst).filter _)
        (fun _ => List.filter_sublist)
  intro j
  by_cases hj : L ≤ (kept j.fst).length
  case neg =>
    exact (List.length_filter_le ..).trans (le_of_not_ge hj)
  let A := (survivorPiece kept indexes cuts j).toFinset
  have info (x : A) : x.val ∈ kept j.fst ∧ packedPathBlock indexes cuts j.fst x.val = j.snd.val := by
    simpa only [survivorPiece,List.mem_filter,decide_eq_true_eq] using List.mem_toFinset.mp x.property
  let embed (x : A) : (kept j.fst).toFinset := ⟨x.val,List.mem_toFinset.mpr (info x).1⟩
  have inject : Function.Injective embed := fun _ _ h => Subtype.ext (congrArg (fun v : (kept j.fst).toFinset => v.val) h)
  have within : univ.image (rank j.fst ∘ embed) ⊆
      (S j.fst).filter fun x => rankBlock (fun i => (paths i).length) cuts j.fst x = j.snd.val := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ (embed u)),
      (packedPathBlock_mem indexes cuts ((sub j.fst).subset (info u).1)).symm.trans (info u).2⟩
  have limit := cap cuts (fun _ h => mem_union_left _ h) j.fst j.snd.val
  rw [show active j.fst = S j.fst from ite_eq_left hj] at limit
  have h := (card_le_card within).trans limit
  rw [card_image_of_injective _ ((inj j.fst).comp inject),card_univ,Fintype.card_coe] at h
  exact (List.toFinset_card_of_nodup (show (survivorPiece kept indexes cuts j).Nodup from
    List.filter_sublist.nodup ((sub _).nodup (simple _)))).symm.trans_le h

theorem survivor_packing (simple : ∀ i, (paths i).Nodup)
    (sub : ∀ i, (kept i).Sublist (paths i)) (free : BridgeFree (Before paths) 7)
    (center : OriginalCenter paths kept) (indexes : PackedPathRanks paths)
    {L : ℕ} (pos : 0 < L) :
    ∃ cuts : Finset (PackedBoundary paths), cuts.card ≤ 2*((∑ i, (kept i).length)/L) ∧
      BridgeFree (Before (survivorPiece kept indexes cuts)) 7 ∧
      ∀ j, (survivorPiece kept indexes cuts j).length ≤ L := by
  obtain ⟨cuts,bound,legal,width⟩ := survivor_packing_long simple sub free center indexes pos
  exact ⟨cuts,bound.trans (Nat.mul_le_mul_left _ (Nat.div_le_div_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)))),legal,width⟩

end OnlineReachabilityPreservers
