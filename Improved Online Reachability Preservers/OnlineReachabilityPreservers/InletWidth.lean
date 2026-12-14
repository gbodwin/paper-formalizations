import OnlineReachabilityPreservers.MixedBlockGuard

/-! Choose a width after an arbitrary fixed loss on the mixed part.
The two budget factors both scale with the loss. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Inlet
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p M R : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def scaled (n p M R : ℕ) := 768000*((320*(gridLevel (M/p) n + 1)*R)*(4*(640*R)))

theorem choose_width (ss : ∀ i, (rows i).Nodup) (hp : 0<p) (long : p≤M)
    (upper : (∑ i, (rows i).length) ≤ M) (enough : M ≤ 40*R*∑ i, (T i).card) :
    ∃ W ≥ M/p, ∃ A : Finset (Fin p), (∀ i ∈ A, gridWidth (M/p) (rows i).length = W) ∧
      M ≤ 320*(gridLevel (M/p) n + 1)*R*(∑ i, if i ∈ A then (T i).card else 0) ∧
      (∑ i, if i ∈ A then 4*((rows i).length+M/p) else 0) ≤
        640*R*(∑ i, if i ∈ A then (T i).card else 0) := by
  let L := M/p
  let t := gridLevel L n + 1
  have ht : 0<t := Nat.succ_pos _
  have budget : p*L ≤ M := Nat.mul_div_le M p
  let u (i : Fin p) : Fin t ⊕ Fin t := .inl ⟨gridLevel L (rows i).length,by
    have len : (rows i).length ≤ n := by
      rw [← List.toFinset_card_of_nodup (ss i)]
      simpa using card_le_univ (rows i).toFinset
    exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.log_mono_right (Nat.div_le_div_right len)))⟩
  let C (i) := R*(T i).card
  have supply : M ≤ 40*∑ i, C i := by
    unfold C; rw [← mul_sum,← mul_assoc]; exact enough
  let D (i : Fin p) := 4*((rows i).length+L)
  have room : (∑ i, D i) ≤ 8*M := by
    unfold D
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  obtain ⟨j,large,fit⟩ := charged_choice u C D ht (hp.trans_le long) supply room
  have weight (i) : (if u i = j then C i else 0) = R*(if u i = j then (T i).card else 0) := by
    unfold C; split <;> simp
  simp_rw [weight,← mul_sum,← mul_assoc] at large fit
  let w (a : Fin t ⊕ Fin t) := L*2^(2^(a.elim Fin.val Fin.val))
  refine ⟨w j,Nat.le_mul_of_pos_right _ (by positivity),univ.filter (fun i => u i = j),?_,?_,?_⟩
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    rfl
  · simpa only [mem_filter,mem_univ,true_and] using large
  · simpa only [mem_filter,mem_univ,true_and] using fit

theorem output (pr : 0<R) (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M) (upper : (∑ i, (rows i).length) ≤ M)
    (sub : ∀ i, T i ⊆ (rows i).toFinset) (enough : M ≤ 40*R*∑ i, (T i).card)
    (ok : Safe rows (M/p) T) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ scaled n p M R*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨W,wide,A,level,large,cost⟩ := choose_width ss hp long upper enough
  let J := ↥(active rows W A)
  let pieces (j : J) := marked rows W T j.val
  have pw := (Nat.div_pos long hp).trans_le wide
  have below (j : J) : (pieces j).Sublist (splitListPaths rows W j.val) := List.filter_sublist
  have total : (∑ j, (pieces j).length) = ∑ i, if i ∈ A then (T i).card else 0 := by
    refine (by_row rows W A (fun j => (marked rows W T j).length)).trans ?_
    apply sum_congr rfl
    intro i _
    split
    · exact mass _ (ss i) _ (sub i) _
    rfl
  have room : Fintype.card J * W ≤ 640*R*∑ j, (pieces j).length := by
    rw [total]
    apply le_trans _ cost
    rw [← smul_eq_mul,← card_univ,← sum_const]
    refine (by_row rows W A (fun _ => W)).le.trans ?_
    apply sum_le_sum
    intro i _
    split
    · rename_i hi
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,blockCount,
        List.toFinset_card_of_nodup (ss i),add_mul,one_mul]
      have h := (gridWidth_bounds (d := (rows i).length) (Nat.div_pos long hp)).2.1
      rw [level i hi] at h
      have := Nat.div_mul_le_self (rows i).length W
      omega
    exact le_rfl
  refine halfSix_capacity_trim (r := 320*(gridLevel (M/p) n + 1)*R) pieces
    (fun j => (below j).nodup (List.filter_sublist.nodup (ss j.val.fst))) (guard ss free one ok A level)
    hn hp dense long wide (by positivity : 0 < 640*R) room
    (fun j => (below j).length_le.trans (localPathBlock_length _ (ss j.val.fst) pw _)) ?_ ?_
  · rw [total]
    exact large
  rw [total]
  refine (sum_le_sum ?_).trans upper
  intro i _
  split
  · exact (card_le_card (sub i)).trans_eq (List.toFinset_card_of_nodup (ss i))
  exact Nat.zero_le _

end OnlineReachabilityPreservers.Inlet
