import OnlineReachabilityPreservers.PeelSelect

/-! Use the new test on projected split bridges for either exclusion rule. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset IncidenceSample
variable {n p k r : ℕ} {half : Bool}

def SplitTest (half : Bool) (k r : ℕ) (rows : Fin p → List (Fin n)) : Prop :=
  Test (pieceIncidences rows univ) (splitSets half k rows) r

theorem of_profile (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (two : 2 ≤ k) (few : splitProfileSmall half k r rows) : SplitTest half k r rows := by
  refine Test.of_weight (d := 2*k-1) ?_ ?_
  · intro e he
    obtain ⟨m,lo,_,eq⟩ := splitSets_size ss he
    exact card_pos.mp (by omega)
  rw [show 2*k-1+1 = 2*k by omega,pieceIncidences_card ss]
  exact few

theorem split_core (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < r) (few : SplitTest half k r rows) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 2*r*(∑ i, (kept i).length) ∧
      ∀ (A : Finset (Fin n)) (B : Finset (Fin p)) (D L : ℕ),
        localOrderAdmissible half k (listRegularizedPaths (restrictListPaths kept A B) D L) := by
  have large (e) (he : e ∈ splitSets half k rows) : 0 < e.card := by
    obtain ⟨m,lo,_,eq⟩ := splitSets_size ss he
    omega
  obtain ⟨del,cost,hit⟩ := Test.avoid few pos (fun e he => card_pos.mp (large e he))
  refine ⟨_,erasePieceIncidences_sublist rows del,?_,splitSets_hit hit⟩
  rw [pieceIncidences_card ss] at cost
  have eq := congrArg (fun t => 2*r*t) (erasePieceIncidences_mass_add_loss ss univ del)
  linarith only [cost,eq]

theorem regularization_list_output_average_of_split_test
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (pos : 0 < r) (few : SplitTest half k r rows)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (rows i).length) (long : p≤∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤(392*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  intro M
  obtain ⟨kept,sub,share,safe⟩ := split_core rows ss pos few
  let K := ∑ i, (kept i).length
  have upper : K ≤ M := sum_le_sum fun i _ => (sub i).length_le
  let H := min M (2*K)
  have low : M ≤ r*H := by
    unfold H
    rcases le_total M (2*K) with h|h
    · rw [min_eq_left h]
      exact Nat.le_mul_of_pos_left _ pos
    rw [min_eq_right h]
    exact share.trans_eq (by change 2*r*K = r*(2*K); ring)
  by_cases small : H ≤ max n p
  · apply regularization_list_output_average_of_linear_mass_with_factor half hn hp dense long
    exact low.trans ((Nat.mul_le_mul_left _ small).trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨v,hv,q,hq,out,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_of_rectangle_splits (M := H) kept
      (fun i => (sub i).nodup (ss i)) half safe hn hp (by omega) (by omega)
      (min_le_right ..) (le_min upper (by change K ≤ 2*K; omega))
  exact ⟨v,hv,q,hq,out,nd,ok,low.trans ((Nat.mul_le_mul_left r mass).trans_eq (by ring)),
    cap.trans (min_le_left ..),caps⟩

theorem regularization_literal_output_average_of_split_test
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i≠[] ∧ (rows i).Nodup) (free : localOrderAdmissible half k rows)
    (two : 2 ≤ k) (pos : 0 < r) (few : SplitTest half k r rows)
    (hn : 0<n) (hp : 0<p) (dense : n≤∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v≤n, ∃ q≤p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M≤(7056*r)*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,hv,q,hq,out,inj,ne,nd,ok,mass,cap,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (retention := 392*r) rows distinct (fun i => (valid i).1) (fun i => (valid i).2)
      free two hn hp dense (regularization_list_output_average_of_split_test rows
        (fun i => (valid i).2) pos few hn hp dense)
  rw [← Nat.mul_assoc] at mass
  exact ⟨v,hv,q,hq,out,inj,fun i => ⟨ne i,nd i⟩,ok,mass,cap,caps⟩

end OnlineReachabilityPreservers.Peel
