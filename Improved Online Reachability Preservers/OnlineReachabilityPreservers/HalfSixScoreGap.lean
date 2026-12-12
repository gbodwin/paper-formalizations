import OnlineReachabilityPreservers.HalfSixAlignedScores

/-! Pack two distinct scores by excluding positions from coarser blocks. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

variable {n p : ℕ}

/-- The largest arc start lies no later than every qualifying return
destination. Thus a nonzero return score bounds the arc score. -/
theorem rowArcRank_le_earlyRank {rows : Fin p → List (Fin n)}
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B) {i : Fin p} {z : Fin n}
    (pos : 0 < rowStartRank rows i (RowEarlyStart rows i z)) :
    rowStartRank rows i (RowArcStart rows i z) ≤ rowStartRank rows i (RowEarlyStart rows i z) := by
  classical
  by_cases hit : ∃ y, RowEarlyStart rows i z y
  · obtain ⟨y,h⟩ := hit
    have top := le_rowStartRank _ h.1.1 h
    obtain ⟨yz,B,C,u,pb,pc,zu,uy,_⟩ := h
    have five : HalfBridgeFree (Before rows) 5 := fun _ h => free (by omega)
    exact (rowArcStart_bound five (fun {_ _ _ _} ne => unique ne) safe yz.1 pb pc zu uy).trans top
  push Not at hit
  simp [rowStartRank,hit] at pos

private theorem rank_le_len (path : Fin p → List (Fin n)) (i : Fin p) (start : Fin n → Prop) :
    rowStartRank path i start ≤ (path i).length := by
  classical
  exact Finset.sup_le fun _ _ => List.idxOf_le_length

/-- A coarse arc block may depend arbitrarily on the return score block.
The only separation needed before the cut is pointwise. -/
theorem halfSixRowPacking_of_arc_blocks {rows : Fin p → List (Fin n)}
    {i : Fin p} {L r target : ℕ} (simple : (rows i).Nodup) (pos : 0 < L)
    (s : Finset (Fin n)) (sub : s ⊆ (rows i).toFinset) (large : target ≤ r * s.card)
    (block : ℕ → ℕ) (mono : Monotone block)
    (apart : ∀ x ∈ s, block ((rows i).idxOf x) ≠ block (rowStartRank rows i (RowArcStart rows i x)))
    (predict : ∀ x ∈ s, ∀ y ∈ s,
      rowStartRank rows i (RowEarlyStart rows i x) / L =
        rowStartRank rows i (RowEarlyStart rows i y) / L →
      block (rowStartRank rows i (RowArcStart rows i x)) =
        block (rowStartRank rows i (RowArcStart rows i y))) :
    HalfSixRowPacking rows i L 2 (5*(r*5)) target := by
  let A (x : Fin n) := rowStartRank rows i (RowArcStart rows i x)
  let B (x : Fin n) := rowStartRank rows i (RowEarlyStart rows i x)
  let K := Fin (block (rows i).length + 1)
  let fromPos (x : Fin n) : K := ⟨block ((rows i).idxOf x),
    Nat.lt_succ_of_le (mono List.idxOf_le_length)⟩
  let toArc (x : Fin n) : K := ⟨block (A x),Nat.lt_succ_of_le (mono (rank_le_len _ _ _))⟩
  let score (x : Fin n) : Fin ((rows i).length / L + 1) :=
    ⟨B x / L,Nat.lt_succ_of_le (Nat.div_le_div_right (rank_le_len _ _ _))⟩
  obtain ⟨t,inside,keep,choice⟩ := exists_fifth_equal_or_cut s fromPos toArc
  have avoid (x) (hx : x ∈ t) (y) (hy : y ∈ t) : block ((rows i).idxOf x) ≠ block (A y) := by
    rcases choice with near | far
    · exact (apart x (inside hx) (congrArg Fin.val (near x hx))).elim
    · exact fun eq => far x hx y hy (Fin.ext eq)
  have mass : target ≤ r*5*t.card := by
    rw [mul_assoc]
    exact large.trans (Nat.mul_le_mul_left _ keep)
  exact halfSixRowPacking_of_tag_or_avoidance simple pos t (inside.trans sub) mass score
    (.inr ⟨block,mono,fun x hx y hy eq =>
      predict x (inside hx) y (inside hy) (congrArg Fin.val eq),avoid⟩)
    (.inl (.inr fun _ _ => rfl))

private theorem gap_quotient {a b w : ℕ} (pos : 0 < w) (low : a + w ≤ b)
    (high : b < a + 2*w) : b/w = a/w + 1 ∨ b/w = a/w + 2 := by
  have l : a/w + 1 ≤ b/w := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [add_mul,one_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self a w) w).trans low
  have h : b/w < a/w + 3 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have x := Nat.mod_add_div a w
    have y := Nat.mod_lt a pos
    rw [add_mul,mul_comm (a/w) w]
    omega
  omega

/-- Endpoints whose two block indices differ by at least w and less than
twice w. The scale w is independent of the target width L. -/
noncomputable def rowScoreGapBand (rows : Fin p → List (Fin n)) (i : Fin p) (L w : ℕ) :=
  (rows i).toFinset.filter fun x =>
    let a := rowStartRank rows i (RowArcStart rows i x) / L
    let b := rowStartRank rows i (RowEarlyStart rows i x) / L
    a + w ≤ b ∧ b < a + 2*w

/-- The two-offset argument works in any monotone coordinates on
the fine score blocks. -/
theorem halfSixRowPacking_of_two_offsets {rows : Fin p → List (Fin n)}
    {i : Fin p} {L r target : ℕ} (simple : (rows i).Nodup) (pos : 0 < L)
    (s : Finset (Fin n)) (subset : s ⊆ (rows i).toFinset) (large : target ≤ r * s.card)
    (f : ℕ → ℕ) (incr : Monotone f)
    (offsets : ∀ x ∈ s,
      let a := rowStartRank rows i (RowArcStart rows i x) / L
      let b := rowStartRank rows i (RowEarlyStart rows i x) / L
      f b = f a + 1 ∨ f b = f a + 2) :
    HalfSixRowPacking rows i L 2 (5*(r*2*5)) target := by
  let block (d : ℕ) := f (d/L)
  let A (x : Fin n) := rowStartRank rows i (RowArcStart rows i x)
  let B (x : Fin n) := rowStartRank rows i (RowEarlyStart rows i x)
  have mono : Monotone block := fun _ _ h => incr (Nat.div_le_div_right h)
  have off (x) (hx : x ∈ s) :
      block (B x) = block (A x) + 1 ∨ block (B x) = block (A x) + 2 := offsets x hx
  let part (k : ℕ) := s.filter fun x => block (B x) = block (A x) + k
  have cover : s ⊆ part 1 ∪ part 2 := by
    intro x hx
    rcases off x hx with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx,h⟩))
  have total := (card_le_card cover).trans (card_union_le _ _)
  have pick : ∃ k, s.card ≤ 2 * (part k).card := by
    by_cases h : s.card ≤ 2 * (part 1).card
    · exact ⟨1,h⟩
    · exact ⟨2,by omega⟩
  obtain ⟨k,keep⟩ := pick
  have sub : part k ⊆ (rows i).toFinset := (filter_subset ..).trans subset
  have mass : target ≤ r*2*(part k).card := by
    rw [mul_assoc]
    exact large.trans (Nat.mul_le_mul_left _ keep)
  refine halfSixRowPacking_of_arc_blocks simple pos (part k) sub mass block mono ?_ ?_
  · intro x hx
    have low : B x ≤ (rows i).idxOf x := by
      apply rowStartRank_le _ (List.mem_toFinset.mp (sub hx))
      intro y hy xy
      exact xy.2.2.asymm hy.1.2.2
    have bound := mono low
    have h := off x (mem_filter.mp hx).1
    change block ((rows i).idxOf x) ≠ block (A x)
    omega
  · intro x hx y hy h
    have left : block (B x) = block (A x) + k := (mem_filter.mp hx).2
    have right : block (B y) = block (A y) + k := (mem_filter.mp hy).2
    have eq : block (B x) = block (B y) := congrArg (fun d : ℕ => f d) h
    exact Nat.add_right_cancel (left.symm.trans (eq.trans right))

/-- At a single positive scale there are only two possible offsets
between the coarse blocks. Keep the larger class before cutting. -/
theorem halfSixRowPacking_of_gap_band {rows : Fin p → List (Fin n)}
    {i : Fin p} {L w r target : ℕ} (simple : (rows i).Nodup) (pos : 0 < L) (pw : 0 < w)
    (large : target ≤ r * (rowScoreGapBand rows i L w).card) :
    HalfSixRowPacking rows i L 2 (5*(r*2*5)) target := by
  refine halfSixRowPacking_of_two_offsets simple pos _ (filter_subset ..) large
    (fun d => d/w) (fun _ _ h => Nat.div_le_div_right h) ?_
  intro x hx
  have h := (mem_filter.mp hx).2
  exact gap_quotient pw h.1 h.2

/-- Level zero contains the compatible endpoints. At positive levels,
sort by the base-two order of the gap between the block indices. -/
noncomputable def rowScoreLevel (rows : Fin p → List (Fin n)) (i : Fin p) (L : ℕ) (x : Fin n) :=
  if x ∈ compatibleRowEndpoints rows i L then 0 else
    Nat.log 2 (rowStartRank rows i (RowEarlyStart rows i x) / L -
      rowStartRank rows i (RowArcStart rows i x) / L) + 1

noncomputable def rowScoreClass (rows : Fin p → List (Fin n)) (i : Fin p) (L k : ℕ) :=
  (rows i).toFinset.filter fun x => rowScoreLevel rows i L x = k

/-- Positive levels cannot arise from a reversed score inequality. -/
theorem rowScoreClass_succ_subset {rows : Fin p → List (Fin n)}
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B) (i : Fin p) (L k : ℕ) :
    rowScoreClass rows i L (k+1) ⊆ rowScoreGapBand rows i L (2^k) := by
  intro x hx
  obtain ⟨on,h⟩ := mem_filter.mp hx
  have off : x ∉ compatibleRowEndpoints rows i L := by
    intro hit
    simp [rowScoreLevel,hit] at h
  let a := rowStartRank rows i (RowArcStart rows i x)
  let b := rowStartRank rows i (RowEarlyStart rows i x)
  have bpos : 0 < b := Nat.pos_of_ne_zero fun eq =>
    off (mem_filter.mpr ⟨on,.inr (.inl eq)⟩)
  have ne : a/L ≠ b/L := fun eq => off (mem_filter.mpr ⟨on,.inr (.inr eq)⟩)
  have order : a/L ≤ b/L := Nat.div_le_div_right (rowArcRank_le_earlyRank free unique safe bpos)
  have positive : b/L - a/L ≠ 0 := by omega
  have level : Nat.log 2 (b/L - a/L) = k := by simpa only [rowScoreLevel,ite_eq_right off,
    Nat.succ.injEq] using h
  have low := Nat.pow_log_le_self 2 positive
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b/L - a/L)
  rw [level] at low
  rw [level,pow_succ,mul_comm] at high
  exact mem_filter.mpr ⟨on,show a/L + 2^k ≤ b/L ∧ b/L < a/L + 2*2^k by omega⟩

/-- One level per row suffices. Each level gives the same finite bound
on the number of pieces, independently of the score gap. -/
theorem halfSixRowPacking_of_score_class {rows : Fin p → List (Fin n)}
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B) {i : Fin p}
    (simple : (rows i).Nodup) {L : ℕ} (pos : 0 < L) (k r : ℕ) :
    HalfSixRowPacking rows i L 2 (50*r) (r * (rowScoreClass rows i L k).card) := by
  cases k with
  | zero =>
    have sub : rowScoreClass rows i L 0 ⊆ compatibleRowEndpoints rows i L := by
      intro x hx
      have h := (mem_filter.mp hx).2
      by_contra off
      simp [rowScoreLevel,off] at h
    obtain ⟨q,fit,pieces,inside,disj,width,mass,arc,river⟩ :=
      halfSixRowPacking_of_compatible_endpoints simple pos (Nat.mul_le_mul_left r (card_le_card sub))
    exact ⟨q,fit,pieces,inside,disj,width,mass.trans (Nat.mul_le_mul_right _ (by omega)),arc,river⟩
  | succ k =>
    have sub := rowScoreClass_succ_subset free unique safe i L k
    have packed := halfSixRowPacking_of_gap_band simple pos (by positivity : 0 < 2^k)
      (Nat.mul_le_mul_left r (card_le_card sub))
    rwa [show 5*(r*2*5) = 50*r by omega] at packed

/-- The choice of level can depend on the row. Only the sum of the
chosen class sizes matters. -/
theorem regularization_list_output_average_half_six_of_score_levels
    {r : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (hr : 0 < r)
    (many : ∃ (kept : Fin p → List (Fin n)) (level : Fin p → ℕ),
      (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ P z B, ¬ SharedDeparture kept P z B) ∧
      (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤ 10 * (∑ i, (kept i).length) ∧
      (∑ i, (kept i).length) ≤ r * ∑ i,
        (rowScoreClass kept i ((∑ j, (rows j).length)/p) (level i)).card) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(4*(10*(50*r))*6*(10*(50*r))*6))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  refine regularization_list_output_average_half_six_of_row_targets rows simple free hn hp dense long
    (by decide : 0 < 2) (by positivity : 0 < 50*r) ?_
  obtain ⟨kept,level,sub,unique,safe,credit,h⟩ := many
  have ok : HalfBridgeFree (Before kept) 6 := localOrderAdmissible_of_sublist (half := true) simple sub free
  rw [mul_sum] at h
  exact ⟨kept,sub,unique,safe,credit,_,h,fun i => halfSixRowPacking_of_score_class ok unique safe
    ((sub i).nodup (simple i)) (Nat.div_pos long hp) (level i) r⟩

/-- A bounded number of occupied levels per repaired row needs no
further distribution hypothesis. Empty rows use level zero. -/
theorem exists_heavy_rowScoreClass {rows : Fin p → List (Fin n)} {i : Fin p} {L r : ℕ}
    (simple : (rows i).Nodup)
    (few : ((rows i).toFinset.image (rowScoreLevel rows i L)).card ≤ r) :
    ∃ k, (rows i).length ≤ r * (rowScoreClass rows i L k).card := by
  let S := (rows i).toFinset
  let F := rowScoreLevel rows i L
  let levels := S.image F
  rw [← List.toFinset_card_of_nodup simple]
  by_cases active : S.Nonempty
  · obtain ⟨k,_,best⟩ := exists_max_image levels (fun k => (rowScoreClass rows i L k).card)
      (active.image F)
    refine ⟨k,?_⟩
    calc
      S.card = ∑ j ∈ levels, (rowScoreClass rows i L j).card :=
        card_eq_sum_card_fiberwise (f := F) (fun _ h => mem_image_of_mem F h)
      _ ≤ ∑ _j ∈ levels, (rowScoreClass rows i L k).card := sum_le_sum best
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ few
  · exact ⟨0,(card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp active)).le.trans (Nat.zero_le _)⟩

end OnlineReachabilityPreservers
