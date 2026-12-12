import OnlineReachabilityPreservers.HalfSixGridOutput

/-! A sufficient condition measured on the input, before the repair. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}

/-- At z there is a qualifying transitive start y and an early return
landing at w, strictly later than y but still before z. -/
noncomputable def orderedScorePairs (rows : Fin p → List (Fin n)) (i : Fin p) : Finset (Fin n) := by
  classical
  exact (rows i).toFinset.filter fun z => ∃ y w,
    RowArcStart rows i z y ∧ Before rows i y w ∧ RowEarlyStart rows i z w

private theorem score_attained {i : Fin p} {f : Fin n → Prop}
    (pos : 0 < rowStartRank rows i f) :
    ∃ y, f y ∧ rowStartRank rows i f = (rows i).idxOf y := by
  classical
  let s := (rows i).toFinset.filter f
  have ne : s.Nonempty := by
    by_contra! empty
    change 0 < s.sup (rows i).idxOf at pos
    simp [empty] at pos
  obtain ⟨y,on,eq⟩ := exists_mem_eq_sup s ne (rows i).idxOf
  exact ⟨y,(mem_filter.mp on).2,eq⟩

theorem gridMixed_subset_orderedScorePairs (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, (kept i).Sublist (rows i)) (L : ℕ) (i : Fin p) :
    gridMixed kept L i ⊆ orderedScorePairs rows i := by
  classical
  have lift {j x y} (h : Before kept j x y) : Before rows j x y :=
    listBefore_of_sublist (ss j) (sub j) h
  intro z hz
  obtain ⟨on,apos,lt,_⟩ := mem_filter.mp hz
  have earlier : rowStartRank kept i (RowArcStart kept i z) <
      rowStartRank kept i (RowEarlyStart kept i z) :=
    lt_of_not_ge fun ge => lt.not_ge (Nat.div_le_div_right ge)
  obtain ⟨y,⟨yz,R,S,t,pr,ps,arc⟩,aeq⟩ := score_attained apos
  obtain ⟨w,⟨wz,B,C,u,pb,pc,zu,uw,early⟩,beq⟩ := score_attained (apos.trans earlier)
  rw [aeq,beq] at earlier
  have yw : Before kept i y w := ⟨yz.1,wz.1,earlier⟩
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp on)),
    y,w,⟨lift yz,R,S,t,pr,ps,?_⟩,lift yw,⟨lift wz,B,C,u,pb,pc,lift zu,lift uw,early⟩⟩
  rcases arc with ⟨yt,zt,a⟩|⟨ty,tz,b⟩
  · exact .inl ⟨lift yt,lift zt,a⟩
  exact .inr ⟨lift ty,lift tz,b⟩

theorem not_persistentMixed_of_few_pairs (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (few : 20*(∑ i, (orderedScorePairs rows i).card) ≤ ∑ i, (rows i).length) :
    ¬ PersistentMixed rows := by
  obtain ⟨S,sub,_,_,one,credit,safe⟩ := exists_half_six_row_endpoint_repair rows ss free
  have low := (Nat.le_add_right (∑ i, (rows i).length) _).trans credit
  intro h
  have high := h S sub one safe low
  have count := sum_le_sum (s := univ) fun i _ => card_le_card
    (gridMixed_subset_orderedScorePairs ss sub ((∑ j, (rows j).length)/p) i)
  omega

end OnlineReachabilityPreservers
