import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.HighGirthSupportTemplate

/-! Opposite pruning on row families with disjoint vertex sets. -/

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

/-- An ordered subfamily using separate vertex labels can be pruned independently. -/
theorem removeOppositeIntersections_of_separated_rows {p q : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] [Nonempty U] (rows : Fin p → List V) (source : Fin q → List U)
    (mark : Fin q ↪o Fin p) (embed : U ↪ V)
    (simple : ∀ i, (source i).Nodup)
    (rowEq : ∀ i, rows (mark i) = (source i).map embed)
    (separate : ∀ (j : Fin p), (∀ i, mark i ≠ j) → ∀ i x, x ∈ rows (mark i) → x ∉ rows j) :
    ∀ i, removeOppositeIntersections rows (mark i) = (removeOppositeIntersections source i).map embed := by
  classical
  have keptSimple (i : Fin q) : (removeOppositeIntersections source i).Nodup :=
    (removeOppositeIntersections_sublist source i).nodup (simple i)
  have openStep {i : Fin q} {x y : U} :
      Before rows (mark i) (embed x) (embed y) ↔ Before source i x y := by
    unfold SourceAudit.BeforeIn
    rw [rowEq]
    exact mappedTemplate_before_iff embed (simple i)
  intro i
  have equality (rank : ℕ) (i : Fin q) (atRank : i.val = rank) :
      removeOppositeIntersections rows (mark i) = (removeOppositeIntersections source i).map embed := by
    induction rank using Nat.strong_induction_on generalizing i with
    | h rank ih =>
      conv_lhs => rw [removeOppositeIntersections]
      conv_rhs => rw [removeOppositeIntersections]
      rw [rowEq, List.filter_map]
      congr 1
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply,decide_eq_true_eq]
      apply not_congr
      constructor
      · rintro ⟨j,y,forward,backward⟩
        obtain ⟨k,represented⟩ : ∃ k, mark k = j.val := by
          by_contra! without
          exact separate j.val without i (embed x) forward.1
            ((removeOppositeIntersections_sublist rows j.val).subset backward.2.1)
        have earlier : k < i := mark.lt_iff_lt.mp (represented ▸ (show j.val < mark i from j.property))
        have rankEarlier : k.val < rank := atRank ▸ earlier
        obtain ⟨u,on,rfl⟩ : ∃ u, u ∈ source i ∧ embed u = y := by
          apply List.mem_map.mp
          simpa only [rowEq] using forward.2.1
        refine ⟨⟨k,earlier⟩,u,openStep.mp forward,?_⟩
        change Before (removeOppositeIntersections rows) j.val (embed u) (embed x) at backward
        unfold SourceAudit.BeforeIn at backward
        rw [← represented,ih _ rankEarlier k rfl] at backward
        exact (mappedTemplate_before_iff embed (keptSimple k)).mp backward
      · rintro ⟨k,y,forward,backward⟩
        have earlier : mark k.val < mark i := mark.strictMono k.property
        have rankEarlier : k.val.val < rank := atRank ▸ k.property
        refine ⟨⟨mark k.val,earlier⟩,embed y,openStep.mpr forward,?_⟩
        change Before (removeOppositeIntersections rows) (mark k.val) (embed y) (embed x)
        unfold SourceAudit.BeforeIn
        rw [ih _ rankEarlier k.val rfl]
        exact (mappedTemplate_before_iff embed (keptSimple k.val)).mpr backward
  exact equality i.val i rfl

/-- Concatenating two components on disjoint labels commutes with pruning. -/
theorem finSumListRows_pruning {n₁ n₂ p₁ p₂ : ℕ} [Nonempty (Fin n₁)] [Nonempty (Fin n₂)]
    (left : Fin p₁ → List (Fin n₁)) (right : Fin p₂ → List (Fin n₂))
    (simpleL : ∀ i, (left i).Nodup) (simpleR : ∀ i, (right i).Nodup) :
    removeOppositeIntersections (finSumListRows left right) =
      finSumListRows (removeOppositeIntersections left) (removeOppositeIntersections right) := by
  let index : Fin p₁ ⊕ Fin p₂ ≃ Fin (p₁+p₂) := finSumFinEquiv
  let labels : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁+n₂) := finSumFinEquiv
  let leftRow : Fin p₁ ↪o Fin (p₁+p₂) := OrderEmbedding.ofStrictMono (fun i => index (.inl i)) (by
    intro i j earlier
    exact earlier)
  let rightRow : Fin p₂ ↪o Fin (p₁+p₂) := OrderEmbedding.ofStrictMono (fun i => index (.inr i)) (by
    intro i j earlier
    change p₁+i.val < p₁+j.val
    exact Nat.add_lt_add_left earlier p₁)
  let leftVertex : Fin n₁ ↪ Fin (n₁+n₂) := ⟨fun x => labels (.inl x),labels.injective.comp Sum.inl_injective⟩
  let rightVertex : Fin n₂ ↪ Fin (n₁+n₂) := ⟨fun x => labels (.inr x),labels.injective.comp Sum.inr_injective⟩
  have leftEq (L : Fin p₁ → List (Fin n₁)) (R : Fin p₂ → List (Fin n₂)) (i : Fin p₁) :
      finSumListRows L R (leftRow i) = (L i).map leftVertex := by
    change (sumListRows L R (index.symm (index (.inl i)))).map labels = _
    rw [index.symm_apply_apply]
    simp [sumListRows,List.map_map,leftVertex,Function.comp_def]
  have rightEq (L : Fin p₁ → List (Fin n₁)) (R : Fin p₂ → List (Fin n₂)) (i : Fin p₂) :
      finSumListRows L R (rightRow i) = (R i).map rightVertex := by
    change (sumListRows L R (index.symm (index (.inr i)))).map labels = _
    rw [index.symm_apply_apply]
    simp [sumListRows,List.map_map,rightVertex,Function.comp_def]
  have disjoint {i j x} (onL : x∈finSumListRows left right (leftRow i))
      (onR : x∈finSumListRows left right (rightRow j)) : False := by
    rw [leftEq] at onL
    rw [rightEq] at onR
    obtain ⟨u,_,uEq⟩ := List.mem_map.mp onL
    obtain ⟨v,_,vEq⟩ := List.mem_map.mp onR
    exact Sum.inl_ne_inr (labels.injective (uEq.trans vEq.symm))
  have prunedL := removeOppositeIntersections_of_separated_rows (finSumListRows left right)
    left leftRow leftVertex simpleL (leftEq left right) (by
      intro j outside i x on
      obtain ⟨k | k,rfl⟩ := index.surjective j
      · exact (outside k rfl).elim
      · exact fun other => disjoint (j := k) on other)
  have prunedR := removeOppositeIntersections_of_separated_rows (finSumListRows left right)
    right rightRow rightVertex simpleR (rightEq left right) (by
      intro j outside i x on
      obtain ⟨k | k,rfl⟩ := index.surjective j
      · exact fun other => disjoint (i := k) other on
      · exact (outside k rfl).elim)
  funext j
  obtain ⟨k | k,rfl⟩ := index.surjective j
  · exact (prunedL k).trans (leftEq _ _ k).symm
  · exact (prunedR k).trans (rightEq _ _ k).symm

end OnlineReachabilityPreservers
