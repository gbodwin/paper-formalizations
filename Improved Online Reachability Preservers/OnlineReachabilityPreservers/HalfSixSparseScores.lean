import OnlineReachabilityPreservers.HalfSixAlignedScores

/-! Delete the smaller of the two sets of score witnesses at each endpoint. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

private theorem thin_backward {X : Type*} [DecidableEq X] (idx : X → ℕ)
    (ban : X → Finset X) (back : ∀ x, ∀ y ∈ ban x, idx y < idx x) (D : ℕ)
    (s : Finset X) (few : ∀ x ∈ s, (ban x).card ≤ D) :
    ∃ t ⊆ s, s.card ≤ (D+1)*t.card ∧ ∀ x ∈ t, ∀ y ∈ t, y ∉ ban x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases active : s.Nonempty
    · obtain ⟨x,hx,top⟩ := exists_max_image s idx active
      let u := s \ insert x (ban x)
      have sub : u ⊆ s := sdiff_subset
      have off : x ∉ u := fun hit => (mem_sdiff.mp hit).2 (mem_insert_self ..)
      have ss : u ⊂ s := ⟨sub,fun h => off (h hx)⟩
      obtain ⟨t,inside,size,ok⟩ := ih u ss (fun z hz => few z (sub hz))
      have out : x ∉ t := fun hit => off (inside hit)
      refine ⟨insert x t,insert_subset hx (inside.trans sub),?_,?_⟩
      · have cover : s ⊆ u ∪ insert x (ban x) := by
          intro z hz
          by_cases h : z ∈ insert x (ban x)
          · exact mem_union.mpr (.inr h)
          exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hz,h⟩))
        have total := (card_le_card cover).trans (card_union_le ..)
        have cap := card_insert_le x (ban x)
        have := few x hx
        rw [card_insert_of_notMem out,mul_add,mul_one]
        omega
      · intro z hz y hy hit
        rcases mem_insert.mp hy with rfl | h
        · exact (top z ((insert_subset hx (inside.trans sub)) hz)).not_gt (back _ _ hit)
        rcases mem_insert.mp hz with rfl | hz
        · exact (mem_sdiff.mp (inside h)).2 (mem_insert_of_mem hit)
        exact ok z hz y h hit
    · rw [not_nonempty_iff_eq_empty.mp active]
      exact ⟨∅,Subset.rfl,by simp,by simp⟩

/-- Count distinct earlier positions, ignoring how many paths witness
the same position. Choose the cheaper score independently at each z. -/
noncomputable def cheaperStarts (rows : Fin p → List (Fin n)) (i : Fin p) (z : Fin n) :=
  let A := (rows i).toFinset.filter (RowArcStart rows i z)
  let B := (rows i).toFinset.filter (RowEarlyStart rows i z)
  if A.card ≤ B.card then A else B

noncomputable def sparseScoreEndpoints (rows : Fin p → List (Fin n)) (i : Fin p) (D : ℕ) :=
  (rows i).toFinset.filter fun z => (cheaperStarts rows i z).card ≤ D

private theorem avoids_smaller {rows out : Fin p → List (Fin n)}
    (simple : ∀ i, (rows i).Nodup) (sub : ∀ i, (out i).Sublist (rows i))
    {i : Fin p} {z : Fin n} (avoid : ∀ y ∈ out i, y ∉ cheaperStarts rows i z) :
    rowStartRank out i (RowArcStart out i z) = 0 ∨ rowStartRank out i (RowEarlyStart out i z) = 0 := by
  have lift {j x y} : Before out j x y → Before rows j x y :=
    listBefore_of_sublist (simple j) (sub j)
  unfold cheaperStarts at avoid
  dsimp only at avoid
  split at avoid
  · left
    have none (y) : ¬ RowArcStart out i z y := by
      rintro ⟨yz,R,S,t,pr,ps,h⟩
      apply avoid y yz.1
      refine mem_filter.mpr ⟨List.mem_toFinset.mpr (lift yz).1,lift yz,R,S,t,pr,ps,?_⟩
      rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩
      · exact .inl ⟨lift a,lift b,c⟩
      exact .inr ⟨lift a,lift b,c⟩
    simp [rowStartRank,none]
  · right
    have none (y) : ¬ RowEarlyStart out i z y := by
      rintro ⟨yz,B,C,u,pb,pc,a,b,c⟩
      exact avoid y yz.1 (mem_filter.mpr ⟨List.mem_toFinset.mpr (lift yz).1,
        lift yz,B,C,u,pb,pc,lift a,lift b,c⟩)
    simp [rowStartRank,none]

/-- The zero-score alternative survives all further ordered restrictions.
This lets us choose the sublists before the usual endpoint repair. -/
theorem exists_hereditary_zero_score (rows : Fin p → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (D : ℕ) :
    ∃ thin : Fin p → List (Fin n), (∀ i, (thin i).Sublist (rows i)) ∧
      (∀ i, (sparseScoreEndpoints rows i D).card ≤ (D+1)*(thin i).length) ∧
      ∀ out : Fin p → List (Fin n), (∀ i, (out i).Sublist (thin i)) →
        ∀ i z, z ∈ out i → rowStartRank out i (RowArcStart out i z) = 0 ∨
          rowStartRank out i (RowEarlyStart out i z) = 0 := by
  have back (i) (z) (y) (hy : y ∈ cheaperStarts rows i z) :
      (rows i).idxOf y < (rows i).idxOf z := by
    unfold cheaperStarts at hy
    dsimp only at hy
    split at hy <;> exact (mem_filter.mp hy).2.1.2.2
  choose t inside mass ok using fun i => thin_backward (rows i).idxOf (cheaperStarts rows i)
    (back i) D (sparseScoreEndpoints rows i D) (fun _ h => (mem_filter.mp h).2)
  let thin (i) := (rows i).filter fun z => decide (z ∈ t i)
  have sub (i) : (thin i).Sublist (rows i) := List.filter_sublist
  have mem {i z} : z ∈ thin i ↔ z ∈ t i := by
    simp only [thin,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (mem_filter.mp (inside i h)).1,h⟩⟩
  refine ⟨thin,sub,?_,?_⟩
  · intro i
    have eq : (thin i).toFinset = t i := by ext; rw [List.mem_toFinset,mem]
    rw [← List.toFinset_card_of_nodup ((sub i).nodup (simple i)),eq]
    exact mass i
  · intro out below i z hz
    exact avoids_smaller simple (fun j => (below j).trans (sub j))
      (fun y hy => ok i z (mem.mp ((below i).subset hz)) y (mem.mp ((below i).subset hy)))

/-- It suffices for a fixed fraction of the original incidences to have
a bounded number of distinct starts for either one of the two scores. -/
theorem regularization_list_output_average_half_six_of_sparse_scores {D r : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (many : (∑ i, (rows i).length) ≤ r * ∑ i, (sparseScoreEndpoints rows i D).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (r*(D+1)*2488320000000)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  obtain ⟨thin,sub,size,zero⟩ := exists_hereditary_zero_score rows simple D
  have mass : M ≤ r*(D+1)*∑ i, (thin i).length := by
    rw [mul_assoc, mul_sum]
    exact many.trans (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => size i))
  by_cases low : (∑ i, (thin i).length) ≤ max n p
  · refine regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp dense long
      (mass.trans ?_)
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by decide)) low
  have nd (i) := (sub i).nodup (simple i)
  have ok : HalfBridgeFree (Before thin) 6 := localOrderAdmissible_of_sublist (half := true) simple sub free
  obtain ⟨kept,below,nd',_,unique,credit,safe⟩ := exists_half_six_row_endpoint_repair thin nd ok
  let L := (∑ i, (thin i).length)/p
  have eq (i) : compatibleRowEndpoints kept i L = (kept i).toFinset := by
    refine filter_true_of_mem ?_
    intro z hz
    rcases zero kept below i z (List.mem_toFinset.mp hz) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  have cover : (∑ i, (kept i).length) ≤ 1 * ∑ i, (compatibleRowEndpoints kept i L).card := by
    rw [one_mul]
    exact sum_le_sum fun i _ => by rw [eq,List.toFinset_card_of_nodup (nd' i)]
  obtain ⟨v,hv,q,hq,clean,good,allowed,keep,upper,caps⟩ :=
    regularization_list_output_average_half_six_of_compatible_endpoints thin nd ok hn hp
      (by omega) (by omega) (by decide : 0 < 1) ⟨kept,below,unique,safe,credit,cover⟩
  refine ⟨v,hv,q,hq,clean,good,allowed,?_,
    upper.trans (sum_le_sum fun i _ => (sub i).length_le),caps⟩
  rw [mul_assoc (r*(D+1))]
  exact mass.trans (Nat.mul_le_mul_left _ keep)

/-- A bound on the mean of the smaller counts suffices. There is no
condition on a particular row or on the larger of its two counts. -/
theorem regularization_list_output_average_half_six_of_mean_starts {D : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    (few : (∑ i, ∑ z ∈ (rows i).toFinset, (cheaperStarts rows i z).card) ≤
      D * ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (2*(2*D+1)*2488320000000)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  apply regularization_list_output_average_half_six_of_sparse_scores (D := 2*D) (r := 2)
    rows simple free hn hp dense long
  let bad (i) := (rows i).toFinset.filter fun z => ¬ (cheaperStarts rows i z).card ≤ 2*D
  have pay : (2*D+1)*(∑ i, (bad i).card) ≤ D * ∑ i, (rows i).length := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) few
    intro i _
    calc
      _ = ∑ _z ∈ bad i, (2*D+1) := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ z ∈ bad i, (cheaperStarts rows i z).card :=
        sum_le_sum fun z hz => lt_of_not_ge (mem_filter.mp hz).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)
  have balance : (∑ i, (sparseScoreEndpoints rows i (2*D)).card) + (∑ i, (bad i).card) =
      ∑ i, (rows i).length := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← List.toFinset_card_of_nodup (simple i)]
    exact card_filter_add_card_filter_not (s := (rows i).toFinset) (fun z => (cheaperStarts rows i z).card ≤ 2*D)
  have small : 2 * (∑ i, (bad i).card) ≤ ∑ i, (rows i).length := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D+1 by omega)
    rw [mul_left_comm]
    refine (Nat.mul_le_mul_left _ pay).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

end OnlineReachabilityPreservers
