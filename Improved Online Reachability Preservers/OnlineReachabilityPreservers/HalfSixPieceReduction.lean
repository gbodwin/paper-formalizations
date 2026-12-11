import OnlineReachabilityPreservers.HalfSixSingleLog
import OnlineReachabilityPreservers.HalfSixRowScores

/-! Reduce output-average cleaning to a row-width construction. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- If at most cp pieces of length at most cM/p retain a 1/r share,
choose at most p of them and trim to one common positive length. -/
private theorem uniform_piece_sample {J : Type*} [Fintype J] [LinearOrder J]
    {M p c r : ℕ} (length : J → ℕ) (hp : 0 < p) (hM : 0 < M)
    (hc : 0 < c) (hr : 0 < r)
    (count : Fintype.card J ≤ c*p) (cap : ∀ j, p * length j ≤ c*M)
    (mass : M ≤ r * ∑ j, length j) :
    ∃ q ≤ p, ∃ e : Fin q ↪o J, ∃ h : ℕ, 0 < h ∧ (∀ i, h ≤ length (e i)) ∧
      M ≤ (4*r*c*r*c)*(q*h) := by
  let b := 2*r*c*p
  have pos : 0 < b := by unfold b; positivity
  let h := (M-1)/b+1
  have high : M ≤ b*h := by
    have := Nat.mod_add_div (M-1) b
    have := Nat.mod_lt (M-1) pos
    unfold h
    rw [Nat.mul_succ]
    omega
  let S := univ.filter fun j => h ≤ length j
  let T := univ.filter fun j => ¬ h ≤ length j
  have low : 2*r*(∑ j ∈ T, length j) ≤ M := by
    have sm : (∑ j ∈ T, length j) ≤ c*p*((M-1)/b) := by
      refine le_trans (b := ∑ _j ∈ T, (M-1)/b) (sum_le_sum ?_) ?_
      · intro j hj
        exact Nat.le_of_lt_succ (lt_of_not_ge (mem_filter.mp hj).2)
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans count)
    refine (Nat.mul_le_mul_left _ sm).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact (Nat.mul_div_le (M-1) b).trans (Nat.sub_le _ _)
  have total : (∑ j ∈ S, length j) + (∑ j ∈ T, length j) = ∑ j, length j :=
    sum_filter_add_sum_filter_not univ (fun j => h ≤ length j) length
  have enough : M ≤ 2*r*(∑ j ∈ S, length j) := by
    rw [← total,mul_add] at mass
    rw [mul_assoc] at low ⊢
    omega
  have width : p*(∑ j ∈ S, length j) ≤ S.card*(c*M) := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ => cap j
  have many : p ≤ 2*r*c*S.card := by
    apply Nat.le_of_mul_le_mul_right _ hM
    refine (Nat.mul_le_mul_left p enough).trans ?_
    rw [mul_left_comm p]
    exact (Nat.mul_le_mul_left _ width).trans_eq (by ring)
  let q := min p S.card
  have fit : p ≤ 2*r*c*q := by
    rcases le_total p S.card with le | le
    · rw [show q = p from min_eq_left le]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · rwa [show q = S.card from min_eq_right le]
  obtain ⟨U,sub,eq⟩ := exists_subset_card_eq (s := S) (show q ≤ S.card from min_le_right ..)
  refine ⟨q,min_le_left ..,U.orderEmbOfFin eq,h,Nat.succ_pos _,fun i =>
    (mem_filter.mp (sub (U.orderEmbOfFin_mem eq i))).2,high.trans ?_⟩
  unfold b
  exact (Nat.mul_le_mul_right h (Nat.mul_le_mul_left (2*r*c) fit)).trans_eq (by ring)

/-- A row-only sufficient condition. Copies may outnumber the original
rows by a fixed factor. No degree bound or lower length bound is needed. -/
theorem regularization_list_output_average_half_six_of_short_pieces
    {J : Type*} [Fintype J] [LinearOrder J] {n p M c r : ℕ}
    (pieces : J → List (Fin n)) (nd : ∀ j, (pieces j).Nodup)
    (free : HalfBridgeFree (Before pieces) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) (hc : 0 < c) (hr : 0 < r)
    (count : Fintype.card J ≤ c*p) (cap : ∀ j, p * (pieces j).length ≤ c*M)
    (mass : M ≤ r * ∑ j, (pieces j).length) (upper : (∑ j, (pieces j).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(4*r*c*r*c))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨q,fit,e,h,_,big,lower⟩ :=
    uniform_piece_sample (fun j => (pieces j).length) hp (hp.trans_le long) hc hr count cap mass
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

open scoped Sigma.Lex

/-- The remaining local packing problem for the two-score approach.
Different rows may make their choices independently. -/
def HalfSixRowPacking {n p : ℕ} (rows : Fin p → List (Fin n)) (i : Fin p) (L c r : ℕ) (target : ℕ := (rows i).length) : Prop :=
  ∃ q ≤ c * (1 + (rows i).length / L), ∃ pieces : Fin q → List (Fin n),
    (∀ j, (pieces j).Sublist (rows i)) ∧
    (∀ ⦃a b x⦄, a ≠ b → x ∈ pieces a → x ∈ pieces b → False) ∧
    (∀ j, (pieces j).length ≤ L) ∧
    target ≤ r * ∑ j, (pieces j).length ∧
    RowScoreSeparated rows pieces (fun _ => i) RowArcStart ∧
    RowScoreSeparated rows pieces (fun _ => i) RowEarlyStart

/-- The mass targets may be distributed nonuniformly across rows.
Their sum must cover the repaired mass. -/
theorem regularization_list_output_average_half_six_of_row_targets
    {n p c r : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (hc : 0 < c) (hr : 0 < r)
    (pack : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) ∧
      (∀ P z B, ¬ SharedDeparture kept P z B) ∧
      (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤ 10 * (∑ i, (kept i).length) ∧
      ∃ target : Fin p → ℕ, (∑ i, (kept i).length) ≤ ∑ i, target i ∧
        ∀ i, HalfSixRowPacking kept i ((∑ j, (rows j).length)/p) c r (target i)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(4*(10*r)*(3*c)*(10*r)*(3*c)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  let L := M/p
  have pos : 0 < L := Nat.div_pos long hp
  obtain ⟨kept,sub,unique,safe,credit,target,cover,localPack⟩ := pack
  have nd (i) := (sub i).nodup (simple i)
  have ok : HalfBridgeFree (Before kept) 6 := localOrderAdmissible_of_sublist (half := true) simple sub free
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  choose q bound parts inside disj width retained arc river using localPack
  let J := Σₗ i : Fin p, Fin (q i)
  let parent (j : J) := j.fst
  let pieces (j : J) := parts j.fst j.snd
  have below (j : J) : (pieces j).Sublist (kept (parent j)) := inside _ _
  have mono : Monotone parent := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases Sigma.Lex.le_def.mp h with lt | ⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  have separate {starts : (Fin p → List (Fin n)) → Fin p → Fin n → Fin n → Prop}
      (test : ∀ i, RowScoreSeparated kept (parts i) (fun _ => i) starts) :
      RowScoreSeparated kept pieces parent starts := by
    rintro ⟨i,a⟩ ⟨j,b⟩ x y z w ne same
    change i = j at same
    subst j
    exact @test i a b x y z w
      (fun eq => ne (by subst b; rfl)) rfl
  have legal : HalfBridgeFree (Before pieces) 6 := by
    refine halfSixFree_of_row_scores parent mono
      (fun {j _ _} h => listBefore_of_sublist (paths := fun j => kept (parent j)) (cut := pieces) (nd _) (below j) h) ?_ ok
      (fun {_ _ _ _} ne => unique ne) safe (separate arc) (separate river)
    rintro ⟨i,a⟩ ⟨j,b⟩ x ne same
    change i = j at same
    subst j
    exact disj i (a := a) (b := b) (x := x) (fun eq => ne (by subst b; rfl))
  have total : (∑ j, (pieces j).length) = ∑ i, ∑ j, (parts i j).length := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Fin (q i))) (fun j => (pieces j).length) (fun j => (parts j.fst j.snd).length) (fun _ => rfl),
      Fintype.sum_sigma]
  have room : Fintype.card J ≤ 3*c*p := by
    have quotient : (∑ i, (kept i).length / L) ≤ 2*p := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [sum_mul]
      refine (sum_le_sum (fun i _ => Nat.div_mul_le_self _ L)).trans (upper.trans ?_)
      have eq : M % p + p*L = M := Nat.mod_add_div M p
      have small := Nat.mod_lt M hp
      have enough := Nat.le_mul_of_pos_right p pos
      rw [mul_assoc]
      omega
    simp only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin]
    refine (sum_le_sum (s := univ) fun i _ => bound i).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    calc
      _ ≤ c*(p+2*p) := Nat.mul_le_mul_left c (Nat.add_le_add_left quotient p)
      _ = _ := by ring
  refine regularization_list_output_average_half_six_of_short_pieces pieces
    (fun j => (below j).nodup (nd _)) legal hn hp dense long
    (by positivity : 0 < 3*c) (by positivity : 0 < 10*r) room ?_ ?_ ?_
  · intro j
    exact ((Nat.mul_le_mul_left p (width j.fst j.snd)).trans (Nat.mul_div_le M p)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  · rw [total,mul_assoc 10 r]
    have keep := sum_le_sum (s := univ) fun i _ => retained i
    rw [← mul_sum] at keep
    exact (Nat.le_add_right M _).trans (credit.trans (Nat.mul_le_mul_left _ (cover.trans keep)))
  · rw [total]
    refine le_trans (sum_le_sum ?_) upper
    intro i _
    let marks (j : Fin (q i)) := (parts i j).toFinset
    have sep : (↑(univ : Finset (Fin (q i))) : Set (Fin (q i))).PairwiseDisjoint marks := by
      intro a _ b _ ne
      exact disjoint_left.mpr fun _ ha hb => disj i ne (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    have within : univ.biUnion marks ⊆ (kept i).toFinset := by
      intro x hx
      obtain ⟨j,_,on⟩ := mem_biUnion.mp hx
      exact List.mem_toFinset.mpr ((inside i j).subset (List.mem_toFinset.mp on))
    have h := card_le_card within
    rw [card_biUnion sep,List.toFinset_card_of_nodup (nd i)] at h
    simpa only [marks,List.toFinset_card_of_nodup ((inside i _).nodup (nd i))] using h

/-- From arbitrary simple input it suffices to solve a separate packing
problem on each repaired row at just one common width. -/
theorem regularization_list_output_average_half_six_of_local_row_packing
    {n p c r : ℕ} (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (hc : 0 < c) (hr : 0 < r)
    (pack : ∀ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) →
      HalfBridgeFree (Before kept) 6 →
      (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) →
      (∀ P z B, ¬ SharedDeparture kept P z B) →
      (∑ i, (rows i).length) + (univ.filter fun i => rows i ≠ []).card ≤ 10 * (∑ i, (kept i).length) →
      ∀ i, HalfSixRowPacking kept i ((∑ j, (rows j).length)/p) c r) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(4*(10*r)*(3*c)*(10*r)*(3*c)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  refine regularization_list_output_average_half_six_of_row_targets rows simple free hn hp dense long hc hr ?_
  obtain ⟨kept,sub,_,ok,unique,credit,safe⟩ := exists_half_six_row_endpoint_repair rows simple free
  exact ⟨kept,sub,unique,safe,credit,fun i => (kept i).length,le_rfl,pack kept sub ok unique safe credit⟩

end OnlineReachabilityPreservers
