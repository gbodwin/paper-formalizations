import OnlineReachabilityPreservers.ShoalNetwork

/-! Cleaning from an optimal three-layer cut. The width and the two
averages are those of the original family before taking sublists. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset River MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem prune (rows : Fin p → List (Fin n)) (W : ℕ) :
    ∃ T K, (∀ P, T P ⊆ (rows P).toFinset) ∧ (∀ P, ∀ x ∈ T P, Crossing rows W P x) ∧
      Clear rows W T ∧ Pack rows W K ∧ tally rows W ≤ (∑ P, (T P).card) + K.card := by
  classical
  obtain ⟨A,B,C,K,cut,paths,eq⟩ := exact_cut (Inlet rows W) (Outlet rows W)
  let D := A ∪ B ∪ C
  let T (P) := (marks rows W P).filter fun x => (P,x) ∉ D
  have sub (P) (x) (m : x ∈ T P) : P ∈ column rows W x :=
    (mem_filter.mp (mem_filter.mp m).1).2
  refine ⟨T,K,fun i x m => List.mem_toFinset.mpr (mem_column.mp (sub i x m)).1,
    fun i x m => (mem_column.mp (sub i x m)).2,
    cut_clear cut sub (fun i x m => (mem_filter.mp m).2),paths,?_⟩
  have total : (∑ P, (marks rows W P).card) = tally rows W := by
    simp only [marks,card_filter]
    rw [sum_comm]
    simp [tally]
  let E (P : Fin p) := (marks rows W P).filter fun x => (P,x) ∈ D
  have partition : (∑ P, (E P).card) + (∑ P, (T P).card) = tally rows W := by
    rw [← total,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => card_filter_add_card_filter_not ..
  have bound : (∑ P, (E P).card) ≤ D.card := by
    rw [← card_sigma]
    let f : (Σ _ : Fin p, Fin n) → Pos n p := fun i => (i.1,i.2)
    apply card_le_card_of_injOn f
    · exact fun _ m => (mem_filter.mp (mem_sigma.mp m).2).2
    rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h
    simp only [f,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  have le : D.card ≤ K.card :=
    (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le A B) _).trans_eq eq)
  omega

open scoped Sigma.Lex

/-- With every nonempty block past the initial one, the sharper
charge for at most M/W slots is available for any legal selection. -/
theorem clean (ss : ∀ i, (rows i).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (sub : ∀ i, T i ⊆ (rows i).toFinset)
    (cross : ∀ i, ∀ x ∈ T i, Crossing rows (4*M/p) i x)
    (legal : BridgeFree (Before (marked rows (4*M/p) T)) 8)
    (share : 97*M ≤ 300*∑ i, (T i).card) : Result n p M := by
  classical
  let W := 4*M/p
  have pos : 0 < W := Nat.div_pos (by omega) hp
  let all := marked rows W T
  let A := univ.filter fun j => all j ≠ []
  have slots := Quay.count A (fun _ => 1) (fun i => Quay.blocks (rows i).length W) (by
    intro j hj
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (mem_filter.mp hj).2
    obtain ⟨hx,e,on⟩ := mem_marked.mp m
    rw [← e]
    exact ⟨Quay.first (cross _ _ on),Quay.place hx⟩)
  have fit : Fintype.card A * W ≤ M := by
    rw [Fintype.card_coe]
    refine le_trans (Nat.mul_le_mul_right W slots) ?_
    rw [sum_mul]
    refine le_trans (sum_le_sum fun i _ => ?_) upper
    unfold Quay.blocks
    split
    · simp
    · rw [Nat.add_sub_cancel]
      exact (Nat.div_mul_le_self ..).trans (Nat.sub_le ..)
  let pieces (j : A) := all j.val
  have under (j : A) : (pieces j).Sublist (splitListPaths rows W j.val) := List.filter_sublist
  have simple (j : A) := (under j).nodup (List.filter_sublist.nodup (ss _))
  have valid : BridgeFree (Before pieces) 8 := by
    intro d size
    exact ⟨fun b => (legal size).false
      (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ e => e))⟩
  have mass : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    have eq : (∑ j, (pieces j).length) = ∑ j, (all j).length := by
      rw [show (∑ j, (pieces j).length) = ∑ j ∈ A, (all j).length from
        A.sum_coe_sort (fun j => (all j).length)]
      apply sum_subset (subset_univ A)
      intro j _ off
      simp [A] at off
      rw [off];rfl
    rw [eq]
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W), (all j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (sub i) W
  have cap : (∑ j, (pieces j).length) ≤ M := by
    rw [mass]
    exact le_trans (sum_le_sum fun i _ =>
      (card_le_card (sub i)).trans_eq (List.toFinset_card_of_nodup (ss i))) upper
  exact River.clean pieces simple valid hn hp dense long fit
    (fun j => (under j).length_le.trans (localPathBlock_length _ (ss _) pos _)) cap
    (by rw [mass];exact share)

theorem many (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M) :
    ∃ K, Pack rows (4*M/p) K ∧ 300*(∑ i, (rows i).length) < 295*M + 300*K.card := by
  let W := 4*M/p
  obtain ⟨T,K,sub,dep,g,pack,eq⟩ := prune rows W
  have low : 50*(∑ i, (rows i).length) < 33*M + 50*tally rows W :=
    lt_of_not_ge fun h => fail (unmarked ss meet safe free hn hp dense long upper h)
  have small : 300*(∑ i, (T i).card) < 97*M :=
    lt_of_not_ge fun h => fail (clean ss hn hp dense long upper sub dep (split ss meet safe free dep g) h)
  refine ⟨K,pack,?_⟩
  omega

theorem many_alternative (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    Result n p M ∨ ∀ thin : Fin p → List (Fin n), (∀ i, (thin i).Sublist (rows i)) →
      LinearMeet thin → NoDirectedComparisonTriangle thin →
      ∃ K, Pack thin (4*M/p) K ∧ 300*(∑ i, (thin i).length) < 295*M + 300*K.card := by
  intro M
  by_cases small : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree (by decide) hn hp dense long small
    exact .inl ⟨v,hv,q,hq,out,nd,ok,by omega,hi,caps⟩
  by_cases done : Result n p M
  · exact .inl done
  refine .inr ?_
  intro thin sub meet safe
  exact many (fun i => (sub i).nodup (ss i)) meet safe
    (localOrderAdmissible_of_sublist (half:=false) ss sub free)
    hn hp (by omega) (by omega) (sum_le_sum fun i _ => (sub i).length_le) done

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) {thin : Fin p → List (Fin n)}
    (sub : ∀ i, (thin i).Sublist (rows i)) (meet : LinearMeet thin)
    (safe : NoDirectedComparisonTriangle thin)
    (low : let M := ∑ i, (rows i).length
      ∀ K, Pack thin (4*M/p) K → 295*M + 300*K.card ≤ 300*∑ i, (thin i).length) :
    Result n p (∑ i, (rows i).length) := by
  rcases many_alternative ss free hn hp dense long with done|bad
  · exact done
  obtain ⟨K,pack,h⟩ := bad thin sub meet safe
  exact (h.not_ge (low K pack)).elim

theorem literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    {thin : Fin p → List (Fin n)}
    (sub : ∀ i, (thin i).Sublist (rows i)) (meet : LinearMeet thin)
    (safe : NoDirectedComparisonTriangle thin)
    (low : let M := ∑ i, (rows i).length
      ∀ K, Pack thin (4*M/p) K → 295*M + 300*K.card ≤ 300*∑ i, (thin i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long => indexed ss free hn hp dense long sub meet safe low)

end OnlineReachabilityPreservers.Shoal
