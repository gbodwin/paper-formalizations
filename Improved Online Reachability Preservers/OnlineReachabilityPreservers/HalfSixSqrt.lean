import OnlineReachabilityPreservers.HalfSixCapacityTrim
import OnlineReachabilityPreservers.HalfSixWidthSelection

/-! Half-six cleaning at output averages with square-root logarithmic loss. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex

/-- The loss is linear in one plus the integer square root of the
binary logarithm of the length range. -/
def halfSixSqrtLoss (n p M : ℕ) : ℕ :=
  let t := Nat.sqrt (Nat.log 2 (n/(M/p))) + 1
  768000*((16000*t)*(4*32100))

/-- A length cap can replace the entire vertex budget in the loss.
The four caps are computed at the output averages. -/
theorem regularization_list_output_average_half_six_sqrt_log_capped {D n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (positive : 0 < ∑ i, (rows i).length)
    (capLen : ∀ i, (rows i).length ≤ D) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ halfSixSqrtLoss D p M * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  change 0 < M at positive
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card simple univ).symm ▸ positive)
  obtain ⟨⟨i,z⟩,_⟩ := present
  have hn := Nat.zero_lt_of_lt z.isLt
  have hp := Nat.zero_lt_of_lt i.isLt
  by_cases small : M < max n p
  · have bound : M ≤ 1 * max (min n M) (min p M) := by omega
    obtain ⟨v,hv,q,hq,clean,nd,ok,mass,cap,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := 6) true
        (lt_min hn positive) (lt_min hp positive) (min_le_right n M) (min_le_right p M) bound
    have one : 0 < halfSixSqrtLoss D p M :=
      Nat.mul_pos (by decide : 0 < 768000) (Nat.mul_pos
        (Nat.mul_pos (by decide : 0 < 16000) (Nat.succ_pos _)) (by decide : 0 < 4*32100))
    exact ⟨v,hv.trans (min_le_left _ _),q,hq.trans (min_le_left _ _),clean,nd,ok,
      mass.trans (Nat.mul_le_mul_right _ one),cap,caps⟩
  have dense : n ≤ M := by omega
  have long : p ≤ M := by omega
  let L := M/p
  let t := Nat.sqrt (Nat.log 2 (D/L)) + 1
  have size : D/L < 2^(t*t) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt _))
  obtain ⟨kept,sub,nd,ok,unique,credit,safe⟩ := exists_half_six_row_endpoint_repair rows simple free
  have upper : (∑ i, (kept i).length) ≤ M := sum_le_sum fun i _ => (sub i).length_le
  have lower := (Nat.le_add_right M _).trans credit
  obtain ⟨W,wide,m,c,cover,cost,pack⟩ := halfSix_charged_selection_local kept nd ok unique safe
    hp long lower upper (show 0 < t by unfold t; omega)
    (fun i => (Nat.div_le_div_right ((sub i).length_le.trans (capLen i))).trans_lt size)
  choose q bound parts inside disj width retained arc river using pack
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
  have keep := sum_le_sum (s := univ) fun i _ => retained i
  rw [← mul_sum,← total] at keep
  have room : Fintype.card J * W ≤ 32100 * ∑ j, (pieces j).length := by
    simp only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,sum_mul]
    have h := sum_le_sum (s := univ) fun i _ => bound i
    rw [sum_add_distrib,← mul_sum] at h
    exact h.trans ((Nat.add_le_add cost le_rfl).trans ((show 640*(∑ i, m i) + 2*(∑ i, m i) = 642*(∑ i, m i) by ring).le.trans ((Nat.mul_le_mul_left 642 keep).trans_eq (by ring))))
  refine halfSix_capacity_trim (r := 16000*t) pieces
    (fun j => (below j).nodup (nd _)) legal hn hp dense long wide (by decide : 0 < 32100)
    room (fun j => width j.fst j.snd) ?_ ?_
  · exact cover.trans ((Nat.mul_le_mul_left _ keep).trans_eq (by ring))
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

/-- No assumptions on overlaps, row lengths or scores are required.
The four caps are computed at the output averages. -/
theorem regularization_list_output_average_half_six_sqrt_log {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ halfSixSqrtLoss n p M * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  refine regularization_list_output_average_half_six_sqrt_log_capped rows simple free positive ?_
  intro i
  rw [← List.toFinset_card_of_nodup (simple i)]
  simpa using card_le_univ (rows i).toFinset

/-- The indexed maximum at the two exact input budgets. -/
theorem localOrderExtremal_output_average_half_six_sqrt_log {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → HalfBridgeFree (Before other) 6 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        M ≤ halfSixSqrtLoss n p M*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨rows,simple,ok,maximal,dense,_⟩ := localOrderExtremal_isDense n p 6 true hn hp
  exact ⟨rows,simple,ok,maximal,regularization_list_output_average_half_six_sqrt_log
    rows simple ok (hn.trans_le dense)⟩

/-- Distinct nonempty path sets at a feasible exact-count maximum. -/
theorem localOrderDistinctExtremal_output_average_half_six_sqrt_log {n p : ℕ}
    (hn : 0 < n) (hp : 0 < p)
    (capacity : p ≤ n + n.choose 2 + (if 2 ≤ n then 1 else 0)) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 6 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 6 →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      let M := ∑ i, (rows i).length
      ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
        HalfBridgeFree (Before clean) 6 ∧
        M ≤ (18*halfSixSqrtLoss n p M)*(∑ i, (clean i).length) ∧
        (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have feasible := (literal_half_feasible_iff_of_four_le (k := 6) (by decide)).mpr capacity
  obtain ⟨rows,distinct,valid,ok,maximal,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 6) true hp feasible
  exact ⟨rows,distinct,valid,ok,maximal,
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := 6)
      rows distinct (fun i => (valid i).1) (fun i => (valid i).2) ok (by decide) hn hp dense
      (fun _ => regularization_list_output_average_half_six_sqrt_log
        rows (fun i => (valid i).2) ok (hn.trans_le dense))⟩

end OnlineReachabilityPreservers
