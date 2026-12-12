import OnlineReachabilityPreservers.HalfSixPieceReduction

/-! Construct short pieces when both scores admit a common block assignment. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- One fifth of a selected portion can be packed at width L. Scores
of any piece occupy one block. If a selected position is in that block,
it must be in that same piece. -/
theorem exists_row_score_tags {n L : ℕ} (path : List (Fin n)) (simple : path.Nodup)
    (pos : 0 < L) (s : Finset (Fin n)) (sub : s ⊆ path.toFinset)
    (score : Fin n → Fin (path.length / L + 1)) :
    ∃ t ⊆ s, s.card ≤ 5 * t.card ∧
    ∃ tag : Fin n → Fin (2 * (path.length/L) + 1),
      (∀ k, (t.filter fun x => tag x = k).card ≤ L) ∧
      (∀ x ∈ t, ∀ y ∈ t, tag x = tag y → score x = score y) ∧
      (∀ x ∈ t, ∀ y ∈ t, path.idxOf x / L = (score y).val → tag x = tag y) := by
  let arrival (x : Fin n) : Fin (path.length / L + 1) :=
    ⟨path.idxOf x / L, Nat.lt_succ_of_le (Nat.div_le_div_right List.idxOf_le_length)⟩
  obtain ⟨t,inside,mass,near | far⟩ := exists_fifth_equal_or_cut s arrival score
  · let tag (x : Fin n) : Fin (2 * (path.length / L) + 1) :=
      ⟨(arrival x).val,by have := (arrival x).isLt; omega⟩
    refine ⟨t,inside,mass,tag,?_,?_,?_⟩
    · intro k
      have fit : (t.filter fun x => tag x = k) ⊆ (localPathBlock path L k.val).toFinset := by
        intro x hx
        obtain ⟨on,eq⟩ := mem_filter.mp hx
        exact List.mem_toFinset.mpr (mem_localPathBlock.mpr
          ⟨List.mem_toFinset.mp (sub (inside on)),congrArg Fin.val eq⟩)
      exact (card_le_card fit).trans ((List.toFinset_card_le _).trans (localPathBlock_length path simple pos _))
    · intro x hx y hy eq
      rw [← near x hx,← near y hy]
      have val := congrArg Fin.val eq
      exact Fin.ext val
    · intro x _ y hy eq
      rw [← near y hy] at eq
      exact Fin.ext eq
  · have packed := exists_bounded_score_bins (inside.trans sub) pos
    rw [List.toFinset_card_of_nodup simple] at packed
    obtain ⟨f,bound,fit,same⟩ := packed score
    let tag (x : Fin n) : Fin (2 * (path.length / L) + 1) := ⟨f x,bound x⟩
    refine ⟨t,inside,mass,tag,?_,fun x _ y _ eq => same x y (congrArg Fin.val eq),?_⟩
    · intro k
      refine (card_le_card ?_).trans (fit k.val)
      intro x hx
      obtain ⟨on,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨on,congrArg Fin.val eq⟩
    · exact fun x hx y hy h => (far x hx y hy (Fin.ext h)).elim

/-- A score is constant on the selected positions, or the supplied
block index agrees with its width-L block there. -/
def ScoreFitsTag {n L : ℕ} {path : List (Fin n)} (s : Finset (Fin n))
    (score : Fin n → Fin (path.length / L + 1)) (f : Fin n → ℕ) : Prop :=
  (∃ a, ∀ x ∈ s, f x = a) ∨ (∀ x ∈ s, f x / L = (score x).val)

/-- A score block containing no selected position cannot enclose a
sibling step. Its width may differ from the target piece width. -/
def ScoreAvoidsPositions {n L : ℕ} {path : List (Fin n)} (s : Finset (Fin n))
    (score : Fin n → Fin (path.length / L + 1)) (f : Fin n → ℕ) : Prop :=
  ∃ block : ℕ → ℕ, Monotone block ∧
    (∀ a ∈ s, ∀ b ∈ s, score a = score b → block (f a) = block (f b)) ∧
    (∀ x ∈ s, ∀ a ∈ s, block (path.idxOf x) ≠ block (f a))

/-- Each axis can use a common tag or avoid all selected positions. -/
theorem halfSixRowPacking_of_tag_or_avoidance {n p L r target : ℕ} {rows : Fin p → List (Fin n)}
    {i : Fin p} (simple : (rows i).Nodup) (pos : 0 < L)
    (s : Finset (Fin n)) (sub : s ⊆ (rows i).toFinset) (large : target ≤ r * s.card)
    (score : Fin n → Fin ((rows i).length / L + 1))
    (arc : ScoreFitsTag (path := rows i) (L := L) s score
      (fun x => rowStartRank rows i (RowArcStart rows i x)) ∨
      ScoreAvoidsPositions (path := rows i) (L := L) s score
        (fun x => rowStartRank rows i (RowArcStart rows i x)))
    (river : ScoreFitsTag (path := rows i) (L := L) s score
      (fun x => rowStartRank rows i (RowEarlyStart rows i x)) ∨
      ScoreAvoidsPositions (path := rows i) (L := L) s score
        (fun x => rowStartRank rows i (RowEarlyStart rows i x))) :
    HalfSixRowPacking rows i L 2 (5*r) target := by
  obtain ⟨t,inside,keep,tag,fit,same,forced⟩ := exists_row_score_tags (rows i) simple pos s sub score
  let J := Fin (2 * ((rows i).length/L) + 1)
  let pieces (j : J) := (rows i).filter fun x => decide (x ∈ t ∧ tag x = j)
  have below (j) : (pieces j).Sublist (rows i) := List.filter_sublist
  have mem {x j} : x ∈ pieces j ↔ x ∈ t ∧ tag x = j := by
    simp only [pieces,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (sub (inside h.1)),h⟩⟩
  have len (j : J) : (pieces j).length = (t.filter fun x => tag x = j).card := by
    have eq : (pieces j).toFinset = t.filter fun x => tag x = j := by
      ext x
      rw [List.mem_toFinset,mem,mem_filter]
    rw [← eq,List.toFinset_card_of_nodup ((below j).nodup simple)]
  have separate {starts : (Fin p → List (Fin n)) → Fin p → Fin n → Fin n → Prop}
      (good : ScoreFitsTag (path := rows i) (L := L) s score
        (fun x => rowStartRank rows i (starts rows i x)) ∨
        ScoreAvoidsPositions (path := rows i) (L := L) s score
          (fun x => rowStartRank rows i (starts rows i x))) :
      RowScoreSeparated rows pieces (fun _ => i) starts := by
    intro j k x y z w apart _ xy zw a ha b hb lo hi
    have on {u} (hu : u ∈ [z,w]) : u ∈ t ∧ tag u = k := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl
      · exact mem.mp zw.1
      · exact mem.mp zw.2.1
    obtain ⟨at',ak⟩ := on ha
    obtain ⟨bt,bk⟩ := on hb
    have before : (rows i).idxOf x < (rows i).idxOf y :=
      (listBefore_of_sublist (paths := fun _ : J => rows i) simple (below j) xy).2.2
    change rowStartRank rows i (starts rows i a) ≤ (rows i).idxOf x at lo
    change (rows i).idxOf y ≤ rowStartRank rows i (starts rows i b) at hi
    rcases good with (⟨u,constant⟩ | agrees) | ⟨block,mono,common,avoid⟩
    · have eq : rowStartRank rows i (starts rows i a) = rowStartRank rows i (starts rows i b) :=
        (constant a (inside at')).trans (constant b (inside bt)).symm
      omega
    · have eq := same a at' b bt (ak.trans bk.symm)
      have lower := Nat.div_le_div_right (c := L) lo
      have upper := Nat.div_le_div_right (c := L) (before.le.trans hi)
      rw [agrees a (inside at')] at lower
      rw [agrees b (inside bt),← eq] at upper
      obtain ⟨xt,xj⟩ := mem.mp xy.1
      exact apart (xj.symm.trans ((forced x xt a at' (le_antisymm upper lower)).trans ak))
    · have eq := common a (inside at') b (inside bt) (same a at' b bt (ak.trans bk.symm))
      have left := mono lo
      have right := mono (before.le.trans hi)
      rw [← eq] at right
      exact avoid x (inside (mem.mp xy.1).1) a (inside at') (le_antisymm right left)
  refine ⟨2*((rows i).length/L)+1,by omega,pieces,below,?_,fun j => (len j).trans_le (fit j),
    ?_,separate arc,separate river⟩
  · intro a b x ne hx hy
    exact ne ((mem.mp hx).2.symm.trans (mem.mp hy).2)
  · have total : (∑ j, (pieces j).length) = t.card := by
      simp_rw [len]
      exact (card_eq_sum_card_fiberwise (f := tag) (t := univ) (fun _ _ => mem_univ _)).symm
    rw [total,mul_comm 5 r,mul_assoc]
    exact large.trans (Nat.mul_le_mul_left _ keep)

/-- The two scores can use the same packing on a portion of size at
least a 1/r share of the row. Scores need only agree at block resolution
and either may instead be constant. -/
theorem halfSixRowPacking_of_common_tag {n p L r target : ℕ} {rows : Fin p → List (Fin n)}
    {i : Fin p} (simple : (rows i).Nodup) (pos : 0 < L)
    (s : Finset (Fin n)) (sub : s ⊆ (rows i).toFinset) (large : target ≤ r * s.card)
    (score : Fin n → Fin ((rows i).length / L + 1))
    (arc : ScoreFitsTag (path := rows i) (L := L) s score
      (fun x => rowStartRank rows i (RowArcStart rows i x)))
    (river : ScoreFitsTag (path := rows i) (L := L) s score
      (fun x => rowStartRank rows i (RowEarlyStart rows i x))) :
    HalfSixRowPacking rows i L 2 (5*r) target := by
  exact halfSixRowPacking_of_tag_or_avoidance simple pos s sub large score (.inl arc) (.inl river)

/-- A row needs special treatment only at endpoints with two nonzero
scores lying in different width-L blocks. -/
noncomputable def compatibleRowEndpoints {n p : ℕ} (rows : Fin p → List (Fin n)) (i : Fin p) (L : ℕ) :
    Finset (Fin n) :=
  (rows i).toFinset.filter fun x =>
    let a := rowStartRank rows i (RowArcStart rows i x)
    let b := rowStartRank rows i (RowEarlyStart rows i x)
    a = 0 ∨ b = 0 ∨ a / L = b / L

/-- Convert a 1/r share of compatible endpoints into a 1/(15r) share, with at
most twice the standard number of pieces. -/
theorem halfSixRowPacking_of_compatible_endpoints {n p L r target : ℕ}
    {rows : Fin p → List (Fin n)} {i : Fin p} (simple : (rows i).Nodup) (pos : 0 < L)
    (large : target ≤ r * (compatibleRowEndpoints rows i L).card) :
    HalfSixRowPacking rows i L 2 (5*(r*3)) target := by
  let a (x : Fin n) := rowStartRank rows i (RowArcStart rows i x)
  let b (x : Fin n) := rowStartRank rows i (RowEarlyStart rows i x)
  let X := (rows i).toFinset
  let A := X.filter fun x => a x = 0
  let B := X.filter fun x => b x = 0
  let E := X.filter fun x => a x / L = b x / L
  have bound : (compatibleRowEndpoints rows i L).card ≤ A.card + B.card + E.card := by
    have sub : compatibleRowEndpoints rows i L ⊆ A ∪ B ∪ E := by
      intro x hx
      obtain ⟨on,ha | hb | he⟩ := mem_filter.mp hx
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨on,ha⟩))))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨on,hb⟩))))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨on,he⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have le (starts : Fin n → Prop) : rowStartRank rows i starts ≤ (rows i).length := by
    classical
    exact Finset.sup_le fun _ _ => List.idxOf_le_length
  let tagA (x : Fin n) : Fin ((rows i).length / L + 1) :=
    ⟨a x / L,Nat.lt_succ_of_le (Nat.div_le_div_right (le (RowArcStart rows i x)))⟩
  let tagB (x : Fin n) : Fin ((rows i).length / L + 1) :=
    ⟨b x / L,Nat.lt_succ_of_le (Nat.div_le_div_right (le (RowEarlyStart rows i x)))⟩
  have share {s : Finset (Fin n)} (h : (compatibleRowEndpoints rows i L).card ≤ 3*s.card) :
      target ≤ r*3*s.card := by
    rw [mul_assoc]
    exact large.trans (Nat.mul_le_mul_left _ h)
  by_cases h : (compatibleRowEndpoints rows i L).card ≤ 3*A.card
  · exact halfSixRowPacking_of_common_tag simple pos A (filter_subset ..) (share h) tagB
      (.inl ⟨0,fun _ hx => (mem_filter.mp hx).2⟩) (.inr fun _ _ => rfl)
  by_cases k : (compatibleRowEndpoints rows i L).card ≤ 3*B.card
  · exact halfSixRowPacking_of_common_tag simple pos B (filter_subset ..) (share k) tagA
      (.inr fun _ _ => rfl) (.inl ⟨0,fun _ hx => (mem_filter.mp hx).2⟩)
  exact halfSixRowPacking_of_common_tag simple pos E (filter_subset ..) (share (s := E) (by omega))
    tagB (.inr fun _ hx => (mem_filter.mp hx).2) (.inr fun _ _ => rfl)

/-- A single lower bound on the total number of compatible endpoints
suffices. No positive per-row fraction is required. -/
theorem regularization_list_output_average_half_six_of_compatible_endpoints
    {n p r : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (hr : 0 < r)
    (many : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ P z B, ¬ SharedDeparture kept P z B) ∧
      (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤ 10 * (∑ i, (kept i).length) ∧
      (∑ i, (kept i).length) ≤ r * ∑ i,
        (compatibleRowEndpoints kept i ((∑ j, (rows j).length)/p)).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(4*(10*(5*(r*3)))*6*(10*(5*(r*3)))*6))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  refine regularization_list_output_average_half_six_of_row_targets rows simple free hn hp dense long
    (by decide : 0 < 2) (by positivity : 0 < 5*(r*3)) ?_
  obtain ⟨kept,sub,unique,safe,credit,h⟩ := many
  refine ⟨kept,sub,unique,safe,credit,?_⟩
  rw [mul_sum] at h
  exact ⟨_,h,fun i => halfSixRowPacking_of_compatible_endpoints ((sub i).nodup (simple i))
    (Nat.div_pos long hp) le_rfl⟩

end OnlineReachabilityPreservers
