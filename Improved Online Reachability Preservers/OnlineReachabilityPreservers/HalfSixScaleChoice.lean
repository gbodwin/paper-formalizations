import OnlineReachabilityPreservers.HalfSixScoreGap

/-! Trade a range of row lengths against a range of score gaps. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L t : ℕ} {rows : Fin p → List (Fin n)}

private theorem scale_gap {a b j : ℕ} (_pos : 0 < L)
    (far : a / (L * 2^j) + 2 ≤ b / (L * 2^j)) :
    a/L + 2^j ≤ b/L := by
  rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at far
  have pow : 0 < 2^j := by positivity
  have bound := (Nat.le_div_iff_mul_le pow).mp far
  rw [add_mul] at bound
  have eq := Nat.div_add_mod (a/L) (2^j)
  have small := Nat.mod_lt (a/L) pow
  rw [mul_comm (2^j)] at eq
  omega

/-- A large gap in the coarse coordinates puts the fine level in a
short interval near the upper end of the row's length range. -/
theorem halfSix_fine_or_coarse_level (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (i : Fin p) {x : Fin n} (on : x ∈ (rows i).toFinset)
    {j : ℕ} (_pos : 0 < L) (bound : (rows i).length / L < 2^(j+t)) :
    rowScoreLevel rows i (L*2^j) x ≤ 1 ∨
      rowScoreLevel rows i L x ∈ Icc (j+1) (j+t) := by
  by_cases small : rowScoreLevel rows i (L*2^j) x ≤ 1
  · exact .inl small
  right
  let a := rowStartRank rows i (RowArcStart rows i x)
  let b := rowStartRank rows i (RowEarlyStart rows i x)
  have off : x ∉ compatibleRowEndpoints rows i (L*2^j) := by
    intro h
    exact small (by simp [rowScoreLevel,h])
  have coarse : a/(L*2^j) + 2 ≤ b/(L*2^j) := by
    generalize h : rowScoreLevel rows i (L*2^j) x = u at small
    cases u with
    | zero => omega
    | succ k =>
      have hit := rowScoreClass_succ_subset free unique safe i (L*2^j) k
        (mem_filter.mpr ⟨on,h⟩)
      have le : a/(L*2^j) + 2^k ≤ b/(L*2^j) := (mem_filter.mp hit).2.1
      exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 1 ≤ k)) _).trans le
  have gap := scale_gap _pos coarse
  have low : 2^j ≤ b/L - a/L := by omega
  have power : 0 < 2^j := by positivity
  have high : b/L - a/L < 2^(j+t) := by
    have h : b ≤ (rows i).length := Finset.sup_le fun _ _ => List.idxOf_le_length
    exact (Nat.sub_le _ _).trans_lt ((Nat.div_le_div_right h).trans_lt bound)
  have diff : x ∉ compatibleRowEndpoints rows i L := by
    intro hit
    rcases (mem_filter.mp hit).2 with h | h | h
    · exact off (mem_filter.mpr ⟨on,.inl h⟩)
    · exact off (mem_filter.mpr ⟨on,.inr (.inl h)⟩)
    change a/L = b/L at h
    have : 0 < 2^j := by positivity
    omega
  simp only [rowScoreLevel,ite_eq_right diff,mem_Icc]
  exact ⟨Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) low),
    Nat.log_lt_of_lt_pow (power.trans_le low).ne' high⟩


private theorem best_level (rows : Fin p → List (Fin n)) (i : Fin p) (W : ℕ) :
    ∃ k, ∀ j, (rowScoreClass rows i W j).card ≤ (rowScoreClass rows i W k).card := by
  let S := (rows i).toFinset.image (rowScoreLevel rows i W)
  obtain ⟨k,_,best⟩ := exists_max_image (insert 0 S)
    (fun j => (rowScoreClass rows i W j).card) (insert_nonempty ..)
  refine ⟨k,fun j => ?_⟩
  by_cases h : (rowScoreClass rows i W j).Nonempty
  · obtain ⟨x,hx⟩ := h
    exact best _ (mem_insert_of_mem (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

private theorem scale_index {d : ℕ} (ht : 0 < t) (size : d/L < 2^(t*t)) :
    ∃ u < t, d/L < 2^(t*u+t) ∧ (u = 0 ∨ L*2^(t*u) ≤ d) := by
  by_cases zero : d/L = 0
  · exact ⟨0,ht,by rw [zero]; positivity,.inl rfl⟩
  let u := Nat.log 2 (d/L) / t
  have small := Nat.log_lt_of_lt_pow zero size
  have lo := Nat.div_mul_le_self (Nat.log 2 (d/L)) t
  have hi := Nat.mod_lt (Nat.log 2 (d/L)) ht
  have eq := Nat.mod_add_div (Nat.log 2 (d/L)) t
  refine ⟨u,(Nat.div_lt_iff_lt_mul ht).mpr small,?_,?_⟩
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold u; omega))
  · by_cases h : L = 0
    · simp [h]
    right
    rw [mul_comm]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < L)).mp
    exact (Nat.pow_le_pow_right (by decide) (by unfold u; rw [mul_comm t]; exact lo)).trans
      (Nat.pow_log_le_self 2 zero)

/-- Choosing one common width and one level on each active row loses
only 3t in mass when the length range has at most t² binary digits.
At widths larger than L, all active rows have at least that width. -/
theorem halfSix_choose_width (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (pos : 0 < L) (ht : 0 < t) (size : n/L < 2^(t*t)) :
    ∃ W ≥ L, ∃ level : Fin p → ℕ, (∑ i, (rows i).length) ≤ 3*t *
      ∑ i, if W = L ∨ W ≤ (rows i).length then (rowScoreClass rows i W (level i)).card else 0 := by
  let width (u : ℕ) := L*2^(t*u)
  choose k best using fun (u : ℕ) (i : Fin p) => best_level rows i (width u)
  let val (u : ℕ) (i : Fin p) :=
    if width u = L ∨ width u ≤ (rows i).length then
      (rowScoreClass rows i (width u) (k u i)).card else 0
  have base : width 0 = L := by simp [width]
  have each (i : Fin p) : (rows i).length ≤ t * val 0 i + 2 * ∑ u ∈ range t, val u i := by
    have len : (rows i).length ≤ n := by
      rw [← List.toFinset_card_of_nodup (simple i)]
      simpa using card_le_univ (rows i).toFinset
    obtain ⟨u,hu,limit,active⟩ := scale_index ht ((Nat.div_le_div_right len).trans_lt size)
    have use : width u = L ∨ width u ≤ (rows i).length := by
      rcases active with e | h
      · subst u; exact .inl base
      exact .inr h
    let S := Icc (t*u+1) (t*u+t)
    let F := rowScoreClass rows i L
    let G := rowScoreClass rows i (width u)
    have cover : (rows i).toFinset ⊆ (S.biUnion F) ∪ ((range 2).biUnion G) := by
      intro x hx
      rcases halfSix_fine_or_coarse_level free unique safe i hx pos limit with h | h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),
          mem_filter.mpr ⟨hx,rfl⟩⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hx,rfl⟩⟩)
    rw [← List.toFinset_card_of_nodup (simple i)]
    refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
    · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => val 0 i) ?_).trans ?_)
      · intro j _
        unfold val F
        rw [ite_eq_left (.inl base),← base]
        exact best 0 i j
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simp [S,Nat.card_Icc])
    · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => val u i) ?_).trans ?_)
      · intro j _
        unfold val
        rw [ite_eq_left use]
        exact best u i j
      rw [sum_const,smul_eq_mul,card_range]
      exact Nat.mul_le_mul_left _ (single_le_sum (f := fun a => val a i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hu))
  obtain ⟨u,_,top⟩ := exists_max_image (range t) (fun a => ∑ i, val a i)
    (nonempty_range_iff.mpr ht.ne')
  refine ⟨width u,Nat.le_mul_of_pos_right _ (by positivity),k u,?_⟩
  have total := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s := univ) (t := range t)] at total
  have all : (∑ a ∈ range t, ∑ i, val a i) ≤ t * ∑ i, val u i := by
    simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum top
  exact total.trans ((Nat.add_le_add (Nat.mul_le_mul_left t (top 0 (mem_range.mpr ht)))
    (Nat.mul_le_mul_left 2 all)).trans_eq (by change _ = 3*t * ∑ i, val u i; ring))

end OnlineReachabilityPreservers
