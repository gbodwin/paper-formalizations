import OnlineReachabilityPreservers.HalfFiveLaterReverseContacts

/-! Bound opposite overlaps by clipping common labels while preserving nonempty rows. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- Cap every opposite overlap by deleting common labels from its earlier
row. The first label of each nonempty row survives. -/
theorem exists_sublists_capping_opposite_overlaps (rows : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 2)
    {width : ℕ} (positive : 0 < width) :
    ∃ kept : Fin p → List V,
      (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ i, rows i ≠ [] → kept i ≠ []) ∧
      (∀ a ∈ orderedOppositePairs kept, ((kept a.1).toFinset ∩ (kept a.2).toFinset).card ≤ width) ∧
      (∑ i, (rows i).length) ≤ (∑ i, (kept i).length) + oppositePairOverlapTail rows width := by
  classical
  let pairs := orderedOppositePairs rows
  let common (a : Fin p × Fin p) := (rows a.1).toFinset ∩ (rows a.2).toFinset
  let candidates (a : pairs) := (univ : Finset V).filter fun x => LaterReversePartner rows x a.val.1 a.val.2
  have candidateSpecs (a : pairs) : (candidates a).card = (common a.val).card - 1 := by
    obtain ⟨x, arrives, reversed⟩ := mem_orderedOppositePairs.mp a.property
    have occupied : (common a.val).Nonempty := ⟨x, mem_inter.mpr
      ⟨List.mem_toFinset.mpr reversed.mem_both.1, List.mem_toFinset.mpr reversed.mem_both.2⟩⟩
    exact laterReversePartner_card_eq_common_sub_one free arrives occupied
  have chooseSets (a : pairs) : ∃ cut ⊆ candidates a, cut.card = (common a.val).card - width := by
    apply exists_subset_card_eq
    rw [candidateSpecs]
    omega
  choose chosen chosenWithin chosenCount using chooseSets
  let cell (a : pairs) (x : V) := (a.val.1, x)
  let mask := (univ : Finset pairs).biUnion fun a => (chosen a).image (cell a)
  let kept := erasePieceIncidences rows mask
  have sub := erasePieceIncidences_sublist rows mask
  have cost : mask.card ≤ oppositePairOverlapTail rows width := by
    calc
      _ ≤ ∑ a : pairs, ((chosen a).image (cell a)).card := card_biUnion_le
      _ = ∑ a : pairs, ((common a.val).card - width) := by
        apply sum_congr rfl
        intro a _
        rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), chosenCount]
      _ = _ := by
        unfold oppositePairOverlapTail
        exact (Finset.sum_subtype pairs (fun _ => Iff.rfl) (fun a => (common a).card - width)).symm
  have clipped {a : pairs} {x : V} (on : x ∈ chosen a) :
      LaterReversePartner rows x a.val.1 a.val.2 := (mem_filter.mp (chosenWithin a on)).2
  have chosenCommon (a : pairs) : chosen a ⊆ common a.val := by
    intro x on
    obtain ⟨_,_,first,second⟩ := clipped on
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr first.2.1, List.mem_toFinset.mpr second.1⟩
  have lifted {i j : Fin p} {x : V} (op : OppositeAtVertex kept x i j) : OppositeAtVertex rows x i j := by
    have lift {r s t} (step : Before kept r s t) : Before rows r s t :=
      listBefore_of_sublist (simple r) (sub r) step
    obtain ⟨y, ways⟩ := op
    exact ⟨y, ways.imp (fun duo => ⟨lift duo.1, lift duo.2⟩)
      (fun duo => ⟨lift duo.1, lift duo.2⟩)⟩
  refine ⟨kept, sub, ?_, ?_, ?_⟩
  · intro i live
    cases shape : rows i with
    | nil => exact (live shape).elim
    | cons head rest =>
      have present : head ∈ rows i := by simp [shape]
      have safe : (i,head) ∉ mask := by
        intro erased
        obtain ⟨a,_,tag⟩ := mem_biUnion.mp erased
        obtain ⟨x,on,eq⟩ := mem_image.mp tag
        have rowEq : a.val.1 = i := congrArg Prod.fst eq
        have labelEq : x = head := congrArg Prod.snd eq
        obtain ⟨_, _, step, _⟩ := clipped on
        have rank := step.2.2
        rw [labelEq, rowEq, shape, List.idxOf_cons_self] at rank
        omega
      exact List.ne_nil_of_mem (mem_erasePieceIncidences.mpr ⟨present,safe⟩)
  · intro a on
    obtain ⟨x, early, pair⟩ := mem_orderedOppositePairs.mp on
    let orig : pairs := ⟨a, mem_orderedOppositePairs.mpr ⟨x, early, lifted pair⟩⟩
    have restrict : (kept a.1).toFinset ∩ (kept a.2).toFinset ⊆ common a \ chosen orig := by
      intro y both
      obtain ⟨first, second⟩ := mem_inter.mp both
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨?_,?_⟩,?_⟩
      · exact List.mem_toFinset.mpr ((sub a.1).subset (List.mem_toFinset.mp first))
      · exact List.mem_toFinset.mpr ((sub a.2).subset (List.mem_toFinset.mp second))
      · intro cut
        have erased : (a.1, y) ∈ mask := mem_biUnion.mpr ⟨orig, mem_univ _, mem_image.mpr ⟨y, cut, rfl⟩⟩
        exact (mem_erasePieceIncidences.mp (List.mem_toFinset.mp first)).2 erased
    have remain := card_le_card restrict
    rw [card_sdiff_of_subset (chosenCommon orig), chosenCount] at remain
    change ((kept a.1).toFinset ∩ (kept a.2).toFinset).card ≤
      (common a).card - ((common a).card - width) at remain
    omega
  · have tally := erasePieceIncidences_mass_add_loss simple univ mask
    have paid := (card_le_card (inter_subset_right : pieceIncidences rows univ ∩ mask ⊆ mask)).trans cost
    change (∑ i, (kept i).length) + (pieceIncidences rows univ ∩ mask).card = ∑ i, (rows i).length at tally
    omega


omit [Fintype V] in
/-- Capping the surviving opposite pairs removes at least the original
upper tail from every lower-threshold total. -/
theorem oppositePairOverlapTail_add_overflow_le_initial (rows kept : Fin p → List V)
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    {threshold width : ℕ} (ordered : threshold ≤ width)
    (fit : ∀ a ∈ orderedOppositePairs kept, ((kept a.1).toFinset ∩ (kept a.2).toFinset).card ≤ width) :
    oppositePairOverlapTail kept threshold + oppositePairOverlapTail rows width ≤
      oppositePairOverlapTail rows threshold := by
  classical
  let pairs := orderedOppositePairs rows
  let remain := orderedOppositePairs kept
  let init (a : Fin p × Fin p) := ((rows a.1).toFinset ∩ (rows a.2).toFinset).card
  let live (a : Fin p × Fin p) := ((kept a.1).toFinset ∩ (kept a.2).toFinset).card
  have contained : remain ⊆ pairs := by
    intro a on
    obtain ⟨x, order, opp⟩ := mem_orderedOppositePairs.mp on
    have lift {r s t} (h : Before kept r s t) : Before rows r s t :=
      listBefore_of_sublist (simple r) (sub r) h
    obtain ⟨y, cases⟩ := opp
    exact mem_orderedOppositePairs.mpr ⟨x, order, y, cases.imp
      (fun duo => ⟨lift duo.1, lift duo.2⟩) (fun duo => ⟨lift duo.1, lift duo.2⟩)⟩
  have same {a : Fin p × Fin p} (on : a ∈ remain) : live a - threshold ≤ (init a - threshold) - (init a - width) := by
    have liveLe : live a ≤ init a := by
      apply card_le_card
      intro x onBoth
      obtain ⟨first, second⟩ := mem_inter.mp onBoth
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr ((sub a.1).subset (List.mem_toFinset.mp first)),
        List.mem_toFinset.mpr ((sub a.2).subset (List.mem_toFinset.mp second))⟩
    have small : live a ≤ width := fit a on
    omega
  change (∑ a ∈ remain, (live a - threshold)) + (∑ a ∈ pairs, (init a - width)) ≤ _
  change _ ≤ ∑ a ∈ pairs, (init a - threshold)
  have left : (∑ a ∈ remain, (live a - threshold)) ≤
      ∑ a ∈ pairs, ((init a - threshold) - (init a - width)) :=
    (sum_le_sum fun _ on => same on).trans
      (sum_le_sum_of_subset_of_nonneg contained (fun _ _ _ => Nat.zero_le _))
  calc
    _ ≤ (∑ a ∈ pairs, ((init a - threshold) - (init a - width))) +
          (∑ a ∈ pairs, (init a - width)) := Nat.add_le_add_right left _
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      omega

end OnlineReachabilityPreservers
