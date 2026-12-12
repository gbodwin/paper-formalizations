import OnlineReachabilityPreservers.HalfSixSparseGap

/-! Account for piece capacity when choosing two widths on a row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L t : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p}

/-- Each slot pays for its full width. The allowance is the overhead
plus twice the target mass. -/
def ChargedRowPack (rows : Fin p → List (Fin n)) (i : Fin p) (W m c : ℕ) : Prop :=
  ∃ q, q*W ≤ c+2*m ∧ ∃ pieces : Fin q → List (Fin n),
    (∀ j, (pieces j).Sublist (rows i)) ∧
    (∀ ⦃a b x⦄, a ≠ b → x ∈ pieces a → x ∈ pieces b → False) ∧
    (∀ j, (pieces j).length ≤ W) ∧
    m ≤ 50 * ∑ j, (pieces j).length ∧
    RowScoreSeparated rows pieces (fun _ => i) RowArcStart ∧
    RowScoreSeparated rows pieces (fun _ => i) RowEarlyStart

theorem ChargedRowPack.empty (rows : Fin p → List (Fin n)) (i : Fin p) (W c : ℕ) :
    ChargedRowPack rows i W 0 c :=
  ⟨0,by simp,fun _ => [],fun j => Fin.elim0 j,fun {a} => Fin.elim0 a,
    fun j => Fin.elim0 j,by simp,fun {a} => Fin.elim0 a,fun {a} => Fin.elim0 a⟩

private theorem fine_charge {g m : ℕ} (pos : 0 < t) (gt : t ≤ g)
    (large : L*t ≤ (rows i).length) (pack : SparseGapPack rows i L g m) :
    ChargedRowPack rows i L m (2*((rows i).length/t)) := by
  obtain ⟨q,fit,pieces,rest⟩ := pack
  refine ⟨q,?_,pieces,rest⟩
  have step : (rows i).length/L/g*L ≤ (rows i).length/t := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    calc
      _ = (rows i).length/L/g*t*L := by ring
      _ ≤ (rows i).length/L/g*g*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ gt)
      _ ≤ (rows i).length/L*L := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ ≤ _ := Nat.div_mul_le_self ..
  have := (Nat.le_div_iff_mul_le pos).mpr large
  have := Nat.div_mul_le_self m L
  have h := Nat.mul_le_mul_right L fit
  rw [add_mul,add_mul,mul_assoc 2,one_mul] at h
  omega

/-- Short rows use a dyadic upper bound. Longer rows use the left
endpoint of a coarser length interval. -/
def halfSixWidth (L : ℕ) {t : ℕ} : Fin t ⊕ Fin t → ℕ
  | .inl v => L*2^(v.val+1)
  | .inr u => L*2^(t*u.val)

theorem halfSixWidth_ge (L : ℕ) (u : Fin t ⊕ Fin t) : L ≤ halfSixWidth L u := by
  cases u <;> exact Nat.le_mul_of_pos_right _ (by positivity)

private theorem short_pack (d : ℕ) (eq : (rows i).length = d)
    (pos : 0 < L) (ht : 0 < t) (small : d/L < 2^t) :
    ∃ u : Fin t ⊕ Fin t, ChargedRowPack rows i (halfSixWidth L u) d (4*(d+L)) := by
  let v := Nat.log 2 (d/L)
  have hv : v < t := Nat.log_lt_of_lt_pow' ht.ne' small
  have low : L*2^v ≤ d+L := by
    by_cases h : d/L = 0
    · simp [v,h]
    rw [mul_comm]
    exact ((Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self 2 h)).trans (Nat.le_add_right ..)
  have high := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d/L))
  refine ⟨.inl ⟨v,hv⟩,1,?_,fun _ => rows i,fun _ => List.Sublist.refl _,?_,?_,?_,?_,?_⟩
  · change 1*(L*2^(v+1)) ≤ _
    rw [one_mul,pow_succ,← mul_assoc]
    omega
  · intro a b _ ne; exact (ne (Subsingleton.elim a b)).elim
  · intro _
    change (rows i).length ≤ L*2^(v+1)
    rw [eq,mul_comm]
    exact high.le
  · simp [eq]; omega
  · intro a b _ _ _ _ ne; exact (ne (Subsingleton.elim a b)).elim
  · intro a b _ _ _ _ ne; exact (ne (Subsingleton.elim a b)).elim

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

/-- Per row, either take a short unsplit option, or account for the
whole length by one coarse and one fine class. The fine overhead
is charged only a 1/t share of the original length. -/
theorem halfSix_width_pair_local (simple : (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (pos : 0 < L) (ht : 0 < t) (size : (rows i).length/L < 2^(t*t)) :
    ∃ u : Fin t ⊕ Fin t, ∃ C F : ℕ,
      (rows i).length ≤ 2*C + t*F ∧
      ChargedRowPack rows i (halfSixWidth L u) C (4*((rows i).length+L)) ∧
      ChargedRowPack rows i L F (2*((rows i).length/t)) := by
  let d := (rows i).length
  obtain ⟨u,hu,limit,active⟩ := scale_index ht size
  by_cases zero : u = 0
  · subst u
    obtain ⟨w,pck⟩ := short_pack d rfl pos ht (by simpa using limit)
    exact ⟨w,d,0,by unfold d; omega,pck,ChargedRowPack.empty ..⟩
  let W := L*2^(t*u)
  have pw : 0 < W := by unfold W; positivity
  have fits : W ≤ d := active.resolve_left zero
  let S := Icc (t*u+1) (t*u+t)
  let F := rowScoreClass rows i L
  let G := rowScoreClass rows i W
  obtain ⟨f,hf,fmax⟩ := exists_max_image S (fun k => (F k).card)
    (nonempty_Icc.mpr (by omega))
  obtain ⟨c,_,cmax⟩ := exists_max_image (range 2) (fun k => (G k).card)
    (nonempty_range_iff.mpr (by decide))
  refine ⟨.inr ⟨u,hu⟩,(G c).card,(F f).card,?_,?_,?_⟩
  · have cover : (rows i).toFinset ⊆ ((range 2).biUnion G) ∪ (S.biUnion F) := by
      intro x hx
      rcases halfSix_fine_or_coarse_level free unique safe i hx pos limit with h | h
      · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),
          mem_filter.mpr ⟨hx,rfl⟩⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hx,rfl⟩⟩)
    rw [← List.toFinset_card_of_nodup simple]
    refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
    · exact card_biUnion_le.trans ((sum_le_sum cmax).trans_eq (by rw [sum_const,card_range,smul_eq_mul]))
    · exact card_biUnion_le.trans ((sum_le_sum fmax).trans_eq (by simp [S,Nat.card_Icc]))
  · obtain ⟨q,hq,parts,sub,disj,width,mass,arc,river⟩ :=
      halfSixRowPacking_of_score_class free unique safe simple pw c 1
    refine ⟨q,?_,parts,sub,disj,width,by simpa [G] using mass,arc,river⟩
    change q*W ≤ _
    have h := Nat.mul_le_mul_right W hq
    rw [mul_assoc,add_mul,one_mul] at h
    have := Nat.div_mul_le_self d W
    unfold d at *
    omega
  · have le := (mem_Icc.mp hf).1
    have tu : t ≤ t*u := Nat.le_mul_of_pos_right _ (by omega)
    have large : L*t ≤ d := (Nat.mul_le_mul_left L ((Nat.lt_two_pow_self (n := t)).le.trans
      (Nat.pow_le_pow_right (by decide) tu))).trans fits
    cases f with
    | zero => omega
    | succ j =>
      have gt : t ≤ 2^j := (Nat.lt_two_pow_self (n := t)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      exact fine_charge ht gt large (halfSix_sparse_gap simple pos (by positivity) _
        (rowScoreClass_succ_subset free unique safe i L j))

/-- Per row, either take a short unsplit option, or account for the
whole length by one coarse and one fine class. The fine overhead
is charged only a 1/t share of the original length. -/
theorem halfSix_width_pair (simple : (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (pos : 0 < L) (ht : 0 < t) (size : n/L < 2^(t*t)) :
    ∃ u : Fin t ⊕ Fin t, ∃ C F : ℕ,
      (rows i).length ≤ 2*C + t*F ∧
      ChargedRowPack rows i (halfSixWidth L u) C (4*((rows i).length+L)) ∧
      ChargedRowPack rows i L F (2*((rows i).length/t)) := by
  let d := (rows i).length
  have len : d ≤ n := by
    unfold d
    rw [← List.toFinset_card_of_nodup simple]
    simpa using card_le_univ (rows i).toFinset
  exact halfSix_width_pair_local simple free unique safe pos ht
    ((Nat.div_le_div_right len).trans_lt size)

end OnlineReachabilityPreservers
