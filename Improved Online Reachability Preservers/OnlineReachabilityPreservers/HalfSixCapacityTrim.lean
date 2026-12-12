import OnlineReachabilityPreservers.HalfSixPieceReduction

/-! Trim equal prefixes when slot capacity is bounded by actual mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem capacity_sample {J : Type*} [Fintype J] [LinearOrder J] {p W b : ℕ}
    (f : J → ℕ) (pw : 0 < W) (pb : 0 < b)
    (room : Fintype.card J * W ≤ b * ∑ j, f j)
    (cap : ∀ j, f j ≤ W) (supply : (∑ j, f j) ≤ 2*(p*W)) :
    ∃ q ≤ p, ∃ e : Fin q ↪o J, ∃ h : ℕ, 0 < h ∧ (∀ i, h ≤ f (e i)) ∧
      (∑ j, f j) ≤ 4*b*(q*h) := by
  let h := (W-1)/(2*b)+1
  have high : W ≤ 2*b*h := by
    have := Nat.mod_add_div (W-1) (2*b)
    have := Nat.mod_lt (W-1) (by omega : 0 < 2*b)
    unfold h
    rw [Nat.mul_succ]
    omega
  let S := univ.filter fun j => h ≤ f j
  let T := univ.filter fun j => ¬ h ≤ f j
  have low : 2 * (∑ j ∈ T, f j) ≤ ∑ j, f j := by
    apply Nat.le_of_mul_le_mul_left _ pb
    rw [← mul_assoc,mul_comm b 2,mul_sum]
    refine (sum_le_sum (g := fun _ => W) ?_).trans ?_
    · intro j hj
      have small := Nat.le_of_lt_succ (lt_of_not_ge (mem_filter.mp hj).2)
      exact (Nat.mul_le_mul_left _ small).trans
        ((Nat.mul_div_le (W-1) (2*b)).trans (Nat.sub_le ..))
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_le_univ T)).trans room
  have total : (∑ j ∈ S, f j) + (∑ j ∈ T, f j) = ∑ j, f j :=
    sum_filter_add_sum_filter_not univ (fun j => h ≤ f j) f
  have sm : (∑ j ∈ S, f j) ≤ S.card*W := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := S) fun j _ => cap j
  let q := min p S.card
  have fit : (∑ j, f j) ≤ 2*(q*W) := by unfold q; rcases min_choice p S.card with e|e <;> rw [e] <;> omega
  obtain ⟨U,sub,eq⟩ := exists_subset_card_eq (s := S) (show q ≤ S.card from min_le_right ..)
  refine ⟨q,min_le_left ..,U.orderEmbOfFin eq,h,Nat.succ_pos _,fun i =>
    (mem_filter.mp (sub (U.orderEmbOfFin_mem eq i))).2,fit.trans ?_⟩
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q high)).trans_eq (by ring)

/-- Select a common length without a loss depending on the original
retention factor. The slot-to-mass ratio b controls the extra loss. -/
theorem halfSix_capacity_trim {J : Type*} [Fintype J] [LinearOrder J] {n p M W b r : ℕ}
    (pieces : J → List (Fin n)) (nd : ∀ j, (pieces j).Nodup)
    (free : HalfBridgeFree (Before pieces) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (wide : M/p ≤ W) (pb : 0 < b) (room : Fintype.card J * W ≤ b*(∑ j, (pieces j).length))
    (cap : ∀ j, (pieces j).length ≤ W)
    (mass : M ≤ r * ∑ j, (pieces j).length) (upper : (∑ j, (pieces j).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(r*(4*b)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have pw := (Nat.div_pos long hp).trans_le wide
  have supply : M ≤ 2*(p*W) := by
    have := Nat.mod_add_div M p
    have := Nat.mod_lt M hp
    have := Nat.mul_le_mul_left p wide
    have := Nat.le_mul_of_pos_right p pw
    omega
  obtain ⟨q,fit,e,h,_,big,keep⟩ := capacity_sample (fun j => (pieces j).length) pw pb room cap
    (upper.trans supply)
  have lower : M ≤ r*(4*b)*(q*h) := by
    rw [mul_assoc r]
    exact mass.trans (Nat.mul_le_mul_left _ keep)
  have hq : 0 < q := by
    by_contra! bad
    rw [show q = 0 from by omega,zero_mul,mul_zero] at lower
    omega
  let rows (i : Fin q) := (pieces (e i)).take h
  have sub (i) : (rows i).Sublist (pieces (e i)) := List.take_sublist ..
  have simple (i) := (sub i).nodup (nd _)
  have allowed : HalfBridgeFree (Before rows) 6 := by
    intro k hk b early
    exact free hk (b.mapPaths e e.injective (fun i _ _ step =>
      listBefore_of_sublist (paths := fun j => pieces (e j)) (nd _) (sub i) step)) (e.strictMono early)
  have len (i) : (rows i).length = h := by simp only [rows,List.length_take,min_eq_left (big i)]
  have total : (∑ i, (rows i).length) = q*h := by simp [len]
  have bounded : (∑ i, (rows i).length) ≤ M := by
    refine (sum_le_sum (fun i _ => (sub i).length_le)).trans ?_
    have image := sum_le_sum_of_subset (f := fun j => (pieces j).length)
      (subset_univ (univ.image e))
    rw [sum_image e.injective.injOn] at image
    exact image.trans upper
  have small (i : Fin q) : (univ.filter fun j => rows j ≠ []).card * (rows i).length ≤
      2 * ∑ j, (rows j).length := by
    rw [len,total]
    have count' : (univ.filter fun j => rows j ≠ []).card ≤ q := by
      simpa using card_le_univ (univ.filter fun j => rows j ≠ [])
    exact (Nat.mul_le_mul_right _ count').trans (by omega)
  rw [← total] at lower
  obtain ⟨v,hv,t,ht,out,valid,ok,keep,ceil,caps⟩ :=
    regularization_list_output_average_half_six_of_row_mean rows simple allowed hn hq dense
      (fit.trans long) lower bounded small
  exact ⟨v,hv,t,ht.trans fit,out,valid,ok,keep,ceil,caps⟩

end OnlineReachabilityPreservers
