import OnlineReachabilityPreservers.FullEightLandingPack
import OnlineReachabilityPreservers.HalfSixWidthSelection

/-! Coarse and fine landing classes at the full cutoff. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n L t W m c : ℕ} {row : List (Fin n)} {f : Fin n → ℕ}

private theorem relax (h : LandingPack row f W m c) {d : ℕ} (le : c ≤ d) :
    LandingPack row f W m d := by
  obtain ⟨q,b,r⟩ := h
  exact ⟨q,b.trans (Nat.add_le_add_right le _),r⟩

private theorem whole (row : List (Fin n)) (f : Fin n → ℕ) (size : row.length ≤ W) :
    LandingPack row f W row.length W := by
  refine ⟨1,by omega,fun _ => row,fun _ => row,⟨?_,?_⟩,fun _ => List.Sublist.refl _,
    fun _ => size,by simp; omega,?_⟩
  · intro i
    refine ⟨0,row.length,?_⟩
    change row = listIndexInterval row 0 row.length
    symm
    apply List.filter_eq_self.mpr
    exact fun _ _ => decide_eq_true ⟨Nat.zero_le _,List.idxOf_le_length⟩
  · intro i j _ ne
    exact (ne (Subsingleton.elim i j)).elim
  · intro i j _ _ _ _ ne
    exact (ne (Subsingleton.elim i j)).elim

/-- Each row has one coarse option and a common fine option. In the
fine option, large offsets pay for the sparsely occupied grid. -/
theorem landing_width_pair (ss : row.Nodup) (le : ∀ x ∈ row, f x ≤ row.idxOf x)
    (pos : 0 < L) (ht : 0 < t) (size : row.length/L < 2^(t*t)) :
    ∃ u : Fin t ⊕ Fin t, ∃ C F : ℕ, row.length ≤ 2*C + t*F ∧
      LandingPack row f (halfSixWidth L u) C (4*(row.length+L)) ∧
      LandingPack row f L F (2*(row.length/t)) := by
  let d := row.length
  obtain ⟨u,hu,limit,active⟩ := scale_index ht size
  by_cases zero : u = 0
  · subst u
    simp only [mul_zero,zero_add] at limit
    let j := Nat.log 2 (d/L)
    have hj : j < t := Nat.log_lt_of_lt_pow' ht.ne' limit
    have low : L*2^j ≤ d+L := by
      by_cases h : d/L = 0
      · simp [j,h]
      rw [mul_comm]
      exact ((Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self 2 h)).trans (Nat.le_add_right ..)
    have high := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d/L))
    refine ⟨.inl ⟨j,hj⟩,d,0,by unfold d; omega,relax (whole row f ?_) ?_,LandingPack.empty ..⟩
    · change d ≤ L*2^(j+1)
      rw [mul_comm]
      exact high.le
    · change L*2^(j+1) ≤ 4*(d+L)
      rw [pow_succ,← mul_assoc]
      omega
  let W := L*2^(t*u)
  have pw : 0 < W := by unfold W; positivity
  have fits : W ≤ d := active.resolve_left zero
  let A := row.toFinset.filter fun x => row.idxOf x/W = f x/W
  let B := row.toFinset.filter fun x => row.idxOf x/W = f x/W+1
  let S := Ico (t*u) (t*u+t)
  let F (j : ℕ) := row.toFinset.filter fun x =>
    f x/L+2^j ≤ row.idxOf x/L ∧ row.idxOf x/L < f x/L+2*2^j
  obtain ⟨j,hj,best⟩ := exists_max_image S (fun j => (F j).card)
    (nonempty_Ico.mpr (by omega))
  have cover : row.toFinset ⊆ A ∪ B ∪ S.biUnion F := by
    intro x hx
    have low := Nat.div_le_div_right (c := W) (le x (List.mem_toFinset.mp hx))
    by_cases eq : row.idxOf x/W = f x/W
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,eq⟩))
    by_cases one : row.idxOf x/W = f x/W+1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,one⟩))
    have far : f x/W+2 ≤ row.idxOf x/W := by omega
    have gap := scale_gap (j := t*u) pos far
    let e := row.idxOf x/L-f x/L
    have elo : 2^(t*u) ≤ e := by unfold e; omega
    have ehi : e < 2^(t*u+t) :=
      (Nat.sub_le _ _).trans_lt ((Nat.div_le_div_right List.idxOf_le_length).trans_lt limit)
    have pe : e ≠ 0 := (show 0 < 2^(t*u) by positivity).trans_le elo |>.ne'
    apply mem_union_right
    refine mem_biUnion.mpr ⟨Nat.log 2 e,mem_Ico.mpr
      ⟨Nat.le_log_of_pow_le (by decide) elo,Nat.log_lt_of_lt_pow pe ehi⟩,mem_filter.mpr ⟨hx,?_⟩⟩
    have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) e
    rw [pow_succ,mul_comm] at upper
    have lower := Nat.pow_log_le_self 2 pe
    change 2^Nat.log 2 e ≤ row.idxOf x/L-f x/L at lower
    change row.idxOf x/L-f x/L < 2*2^Nat.log 2 e at upper
    omega
  refine ⟨.inr ⟨u,hu⟩,max A.card B.card,(F j).card,?_,?_,?_⟩
  · have h := (card_le_card cover).trans ((card_union_le ..).trans
      (Nat.add_le_add (card_union_le ..) (card_biUnion_le.trans (sum_le_sum best))))
    rw [List.toFinset_card_of_nodup ss,sum_const,smul_eq_mul] at h
    have num : S.card = t := by simp [S]
    rw [num] at h
    omega
  · change LandingPack row f W _ _
    rcases le_total A.card B.card with ab|ba
    · rw [max_eq_right ab]
      refine relax (landing_gap_block ss pw (by decide : 0 < 1) B (filter_subset ..) ?_) ?_
      · intro x hx
        have := (mem_filter.mp hx).2
        omega
      rw [Nat.div_one,add_mul,one_mul]
      have := Nat.div_mul_le_self row.length W
      unfold d at fits
      omega
    rw [max_eq_left ba]
    exact relax (landing_same_block ss pw A (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
      (by unfold d at fits; omega)
  · refine relax (landing_gap_block ss pos (by positivity : 0 < 2^j) (F j)
      (filter_subset ..) (fun _ h => (mem_filter.mp h).2)) ?_
    have tu : t ≤ t*u := Nat.le_mul_of_pos_right _ (by omega)
    have gt : t ≤ 2^j := (Nat.lt_two_pow_self (n := t)).le.trans
      (Nat.pow_le_pow_right (by decide) (tu.trans (mem_Ico.mp hj).1))
    have large : L*t ≤ d := (Nat.mul_le_mul_left L ((Nat.lt_two_pow_self (n := t)).le.trans
      (Nat.pow_le_pow_right (by decide) tu))).trans fits
    have first : d/L/2^j*L ≤ d/t := by
      apply (Nat.le_div_iff_mul_le ht).mpr
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right L ((Nat.mul_le_mul_left _ gt).trans
        (Nat.div_mul_le_self ..))).trans (Nat.div_mul_le_self ..)
    have second := (Nat.le_div_iff_mul_le ht).mpr large
    rw [add_mul,one_mul]
    unfold d at *
    omega

end OnlineReachabilityPreservers
