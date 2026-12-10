import OnlineReachabilityPreservers.HalfFiveBlockInitialPotential

/-! Restrict selected pairs to their common labels and keep those
incidences protected while cleaning the remaining rows. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [Fintype V] [LinearOrder V] {p : ℕ}

/-- A matching on rows is a fixed-point-free partial involution. -/
def IsOppositeRowMatching (mate : Fin p → Option (Fin p)) : Prop :=
  ∀ ⦃i j⦄, mate i = some j → i ≠ j ∧ mate j = some i

/-- Keep only common labels in matched rows. Leave unmatched rows whole. -/
noncomputable def matchedCommonLabelRows (rows : Fin p → List V) (mate : Fin p → Option (Fin p))
    (i : Fin p) : List V :=
  match mate i with
  | none => rows i
  | some j => (rows i).filter fun x => decide (x ∈ rows j)

omit [Fintype V] in
theorem matchedCommonLabelRows_sublist (rows : Fin p → List V) (mate : Fin p → Option (Fin p)) (i : Fin p) :
    (matchedCommonLabelRows rows mate i).Sublist (rows i) := by
  cases h : mate i with
  | none => simp [matchedCommonLabelRows,h]
  | some j =>
    rw [matchedCommonLabelRows,h]
    exact List.filter_sublist

omit [Fintype V] in
private theorem clipped_pair_has_unique_opposite {rows : Fin p → List V} {mate : Fin p → Option (Fin p)}
    (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 2)
    (matching : IsOppositeRowMatching mate) {i j k : Fin p} {x y : V} (paired : mate i = some j)
    (forward : Before (matchedCommonLabelRows rows mate) i x y)
    (backward : Before (matchedCommonLabelRows rows mate) k y x) : j = k := by
  have ij : i ≠ j := (matching paired).1
  have xy := listBefore_of_sublist (simple i) (matchedCommonLabelRows_sublist rows mate i) forward
  have yx := listBefore_of_sublist (simple k) (matchedCommonLabelRows_sublist rows mate k) backward
  have member {v : V} (on : v ∈ matchedCommonLabelRows rows mate i) : v ∈ rows j := by
    rw [matchedCommonLabelRows,paired,List.mem_filter,decide_eq_true_eq] at on
    exact on.2
  have jBack : Before rows j y x :=
    (listBefore_total (member forward.1) (member forward.2.1) (listBefore_ne forward)).resolve_left
      (no_parallel_list_steps free le_rfl ij xy)
  by_contra different
  exact no_parallel_list_steps free le_rfl different jBack yx

omit [Fintype V] in
/-- On a half-two-free family, clipping to common labels makes all
incidences of each selected pair a compatible protected cohort. -/
theorem matchedCommonLabelRows_compatible (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 2) (mate : Fin p → Option (Fin p))
    (matching : IsOppositeRowMatching mate) :
    MarkedOppositeCohorts (matchedCommonLabelRows rows mate) (fun i _ => mate i) := by
  intro i j x y forward backward
  cases hi : mate i with
  | none =>
    cases hj : mate j with
    | none => exact Or.inl ⟨hi,hi,hj,hj⟩
    | some k =>
      have eq := clipped_pair_has_unique_opposite simple free matching hj backward forward
      subst k
      have bad : (some j : Option (Fin p)) = none := (matching hj).2.symm.trans hi
      cases bad
  | some k =>
    have eq := clipped_pair_has_unique_opposite simple free matching hi forward backward
    subst k
    have hj := (matching hi).2
    exact Or.inr ⟨hi,hi,hj,hj⟩

omit [Fintype V] in
/-- The charge after clipping can be computed on the original unmatched
rows. The protected pairs leave no unmarked incidences. -/
theorem unmarked_matchedCommonLabelRows (rows : Fin p → List V) (mate : Fin p → Option (Fin p))
    (i : Fin p) : unmarkedOppositeRows (matchedCommonLabelRows rows mate) (fun j _ => mate j) i =
    if mate i = none then rows i else [] := by
  cases h : mate i <;> simp [unmarkedOppositeRows,matchedCommonLabelRows,h]

omit [Fintype V] in
/-- The unmarked overlap sums use exactly the initial opposite pairs
whose two rows are unmatched. -/
theorem sum_overlapWeights_unmarked_matchedCommonLabelRows
    (rows : Fin p → List V) (mate : Fin p → Option (Fin p)) (weight : ℕ → ℕ) :
    let residual := unmarkedOppositeRows (matchedCommonLabelRows rows mate) (fun i _ => mate i)
    (∑ a ∈ orderedOppositePairs residual, weight (((residual a.1).toFinset ∩ (residual a.2).toFinset).card)) =
      ∑ a ∈ (orderedOppositePairs rows).filter (fun a => mate a.1 = none ∧ mate a.2 = none),
        weight (((rows a.1).toFinset ∩ (rows a.2).toFinset).card) := by
  let residual := unmarkedOppositeRows (matchedCommonLabelRows rows mate) (fun i _ => mate i)
  have entries (i : Fin p) : residual i = if mate i = none then rows i else [] :=
    unmarked_matchedCommonLabelRows rows mate i
  have pairs : orderedOppositePairs residual =
      (orderedOppositePairs rows).filter (fun a => mate a.1 = none ∧ mate a.2 = none) := by
    ext a
    rw [mem_filter,mem_orderedOppositePairs,mem_orderedOppositePairs]
    by_cases left : mate a.1 = none <;> by_cases right : mate a.2 = none <;>
      simp [LaterOppositeAtVertex,OppositeAtVertex,SourceAudit.BeforeIn,entries,left,right]
  dsimp only
  rw [show unmarkedOppositeRows (matchedCommonLabelRows rows mate) (fun i _ => mate i) = residual from rfl,pairs]
  apply sum_congr rfl
  intro a on
  obtain ⟨left,right⟩ := (mem_filter.mp on).2
  rw [entries a.1,entries a.2,ite_eq_left left,ite_eq_left right]

omit [Fintype V] in
/-- A matched row retains exactly its number of shared labels, while an
unmatched row retains its original length. -/
theorem matchedCommonLabelRows_length (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (mate : Fin p → Option (Fin p)) (i : Fin p) :
    (matchedCommonLabelRows rows mate i).length =
      match mate i with
      | none => (rows i).length
      | some j => ((rows i).toFinset ∩ (rows j).toFinset).card := by
  cases h : mate i with
  | none => simp [matchedCommonLabelRows,h]
  | some j =>
    rw [← List.toFinset_card_of_nodup ((matchedCommonLabelRows_sublist rows mate i).nodup (simple i))]
    congr 1
    ext x
    simp [matchedCommonLabelRows,h]

omit [Fintype V] in
/-- The clipping cost is the sum of unmatched labels on matched rows.
Each endpoint contributes its own removed incidences exactly once. -/
theorem matchedCommonLabelRows_mass_add_cost (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (mate : Fin p → Option (Fin p)) :
    (∑ i, (matchedCommonLabelRows rows mate i).length) +
      (∑ i, match mate i with
        | none => 0
        | some j => (rows i).length-((rows i).toFinset ∩ (rows j).toFinset).card) =
        ∑ i, (rows i).length := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have sub := (matchedCommonLabelRows_sublist rows mate i).length_le
  rw [matchedCommonLabelRows_length rows simple] at sub ⊢
  cases h : mate i with
  | none => simp
  | some j =>
    simp only [h] at sub ⊢
    exact Nat.add_sub_of_le sub

omit [Fintype V] in
/-- The protected mass is the sum of common-label counts over matched endpoints. -/
theorem matchedCommonLabelRows_protected_mass (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (mate : Fin p → Option (Fin p)) :
    protectedIncidenceCount (matchedCommonLabelRows rows mate) (fun i _ => mate i) =
      ∑ i, match mate i with
        | none => 0
        | some j => ((rows i).toFinset ∩ (rows j).toFinset).card := by
  unfold protectedIncidenceCount
  apply sum_congr rfl
  intro i _
  cases h : mate i with
  | none => simp [h]
  | some j =>
    have simpleClip := (matchedCommonLabelRows_sublist rows mate i).nodup (simple i)
    simpa [h,List.toFinset_card_of_nodup simpleClip] using matchedCommonLabelRows_length rows simple mate i

/-- Clip and protect a matching, then use the actual potential on the
unmatched rows. The charged loss uses the original, unclipped mass. -/
theorem regularization_list_frozen_half_five_of_matched_common_clipping {n : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Option (Fin p)) (matching : IsOppositeRowMatching mate)
    (paid : let M := ∑ i, (rows i).length
      let clipped := matchedCommonLabelRows rows mate
      let C := M-∑ i, (clipped i).length
      let P := protectedIncidenceCount clipped (fun i _ => mate i)
      let residual := unmarkedOppositeRows clipped (fun i _ => mate i)
      let F := oppositePairOverlapPotential residual
      let E := oppositePairOverlapExcess residual
      200*C+100*F ≤ 81*M ∨ 180*C+60*F+20*E ≤ 61*M+20*P)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  apply regularization_list_frozen_half_five_of_partner_mass rows simple free _ hn hp dense long
  let clipped := matchedCommonLabelRows rows mate
  have sub (i : Fin p) := matchedCommonLabelRows_sublist rows mate i
  have clipSimple (i : Fin p) : (clipped i).Nodup := (sub i).nodup (simple i)
  have matched := matchedCommonLabelRows_compatible rows simple
    (fun _ h => free (h.trans (by decide))) mate matching
  have clipMass : (∑ i, (clipped i).length) ≤ ∑ i, (rows i).length :=
    sum_le_sum (fun i _ => (sub i).length_le)
  dsimp only at paid
  rcases paid with half | excess
  · obtain ⟨kept,keepSub,_,unique,mass⟩ :=
      exists_partner_repair_with_protected_cells_of_initial_potential clipped clipSimple _ matched
    exact ⟨kept,fun i => (keepSub i).trans (sub i),unique,by dsimp [clipped] at clipMass mass; omega⟩
  · obtain ⟨kept,keepSub,_,unique,mass⟩ :=
      exists_partner_repair_with_protected_overlap_excess_of_initial_potential clipped clipSimple _ matched
    exact ⟨kept,fun i => (keepSub i).trans (sub i),unique,by dsimp [clipped] at clipMass mass; omega⟩

/-- The matching and clipping test also gives a distinct nonempty witness. -/
theorem regularization_literal_frozen_half_five_of_matched_common_clipping {n : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (mate : Fin p → Option (Fin p)) (matching : IsOppositeRowMatching mate)
    (paid : let M := ∑ i, (rows i).length
      let clipped := matchedCommonLabelRows rows mate
      let C := M-∑ i, (clipped i).length
      let P := protectedIncidenceCount clipped (fun i _ => mate i)
      let residual := unmarkedOppositeRows clipped (fun i _ => mate i)
      let F := oppositePairOverlapPotential residual
      let E := oppositePairOverlapExcess residual
      200*C+100*F ≤ 81*M ∨ 180*C+60*F+20*E ≤ 61*M+20*P)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,live,simple,allowed,retain,upper,caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_matched_common_clipping
        rows (fun i => (valid i).2) free mate matching paid hn hp dense long)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨live i,simple i⟩,allowed,retain,upper,caps⟩

/-- Each closed block may choose its own clipping and compare it to the
bound without clipping. The resulting repairs merge in the original row order. -/
theorem exists_partner_repair_of_closed_blocks_with_common_clipping {C : Type*} [Fintype C]
    (rows : Fin p → List V) (simple : ∀ i, (rows i).Nodup)
    (block : Fin p → V → C) (closed : OppositeComparisonsStayInBlocks rows block)
    (mate : C → Fin p → Option (Fin p)) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧
      (∑ c, max (oppositePartnerRepairBoundWithInitialPotential (oppositeBlockRows rows block c))
        (oppositePartnerRepairBoundWithInitialPotential (matchedCommonLabelRows (oppositeBlockRows rows block c)
          (mate c)))) ≤ ∑ i, (kept i).length := by
  apply exists_opposite_partner_repair_of_blockwise_bounds rows simple block closed _
  intro c
  let pieces := oppositeBlockRows rows block c
  let clipped := matchedCommonLabelRows pieces (mate c)
  have piecesSimple (i : Fin p) : (pieces i).Nodup := List.filter_sublist.nodup (simple i)
  have clippedSub (i : Fin p) := matchedCommonLabelRows_sublist pieces (mate c) i
  apply exists_partner_repair_of_max pieces
  · exact exists_partner_repair_at_bound_with_initial_potential pieces piecesSimple
  · obtain ⟨kept,sub,unique,mass⟩ := exists_partner_repair_at_bound_with_initial_potential clipped
      (fun i => (clippedSub i).nodup (piecesSimple i))
    exact ⟨kept,fun i => (sub i).trans (clippedSub i),unique,mass⟩

end OnlineReachabilityPreservers
