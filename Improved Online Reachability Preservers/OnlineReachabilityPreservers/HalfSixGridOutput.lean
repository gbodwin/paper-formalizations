import OnlineReachabilityPreservers.HalfSixGridMixed
import OnlineReachabilityPreservers.HalfSixCapacityTrim

/-! A double logarithm at output averages unless more than half
of the repaired incidences have the mixed score pattern. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex

def halfSixGridLoss (n p M : ℕ) := 768000*((16000*(gridLevel (M/p) n + 1))*(4*32100))

theorem halfSix_grid_output {n p M : ℕ} (kept : Fin p → List (Fin n))
    (nd : ∀ i, (kept i).Nodup) (ok : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B)
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (upper : (∑ i, (kept i).length) ≤ M)
    (credit : M ≤ 20*((∑ i, gridCommon kept (M/p) i) + ∑ i, gridMissed kept (M/p) i)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ halfSixGridLoss n p M*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let t := gridLevel (M/p) n + 1
  obtain ⟨W,wide,m,c,cover,cost,pack⟩ := grid_charged_selection nd hp long upper credit
  change M ≤ 320*t*(∑ i, m i) at cover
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

/-- The exceptional case quantifies over every sufficiently large repaired sublist. -/
def PersistentMixed {n p : ℕ} (rows : Fin p → List (Fin n)) : Prop :=
  let M := ∑ i, (rows i).length
  ∀ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) →
    (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) →
    (∀ P z B, ¬ SharedDeparture kept P z B) →
    M ≤ 10*∑ i, (kept i).length →
    (∑ i, (kept i).length) < 2*∑ i, (gridMixed kept (M/p) i).card

theorem regularization_list_output_average_half_six_grid {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0<n) (hp : 0<p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (good : ¬ PersistentMixed rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ halfSixGridLoss n p M*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  by_contra missing
  apply good
  intro kept sub unique safe lower
  by_contra! few
  have ss (i) := (sub i).nodup (simple i)
  have allowed : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) simple sub free
  exact missing (halfSix_grid_output kept ss allowed unique safe hn hp dense long
    (sum_le_sum fun i _ => (sub i).length_le) (grid_credit ss allowed unique safe _ lower few))

theorem regularization_literal_output_average_half_six_grid {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0<n) (hp : 0<p) (dense : n ≤ ∑ i, (rows i).length) (good : ¬ PersistentMixed rows) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*halfSixGridLoss n p M)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := halfSixGridLoss n p (∑ i, (rows i).length)) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_grid rows
        (fun i => (valid i).2) free hn hp dense long good)
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers
