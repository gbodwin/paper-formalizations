import OnlineReachabilityPreservers.SeatGuard

/-! Delete only terminal positions that can fail every endpoint test. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset River
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M : ℕ} {rows : Fin p → List (Fin n)}

def Risk (rows : Fin p → List (Fin n)) (W : ℕ) (t : Fin n) (R : Fin p) :=
  (∃ s, R ∈ column rows W s ∧ Before rows R s t ∧
    (rows R).idxOf s/W = (rows R).idxOf t/W ∧ ¬Landing rows W s R) ∧
  (both rows W t).Nonempty ∧ ∃ P, Contact rows W t R P

noncomputable def count (rows : Fin p → List (Fin n)) (W : ℕ) :=
  ∑ t, ((column rows W t).filter (Risk rows W t)).card

theorem prune (rows : Fin p → List (Fin n)) (W : ℕ) :
    ∃ T : Fin p → Finset (Fin n), (∀ i, T i ⊆ (rows i).toFinset) ∧
      (∀ i, ∀ x ∈ T i, Crossing rows W i x) ∧ Guard rows W T ∧
      (∑ i, (T i).card) + count rows W = tally rows W := by
  let S (x) := (column rows W x).filter fun i => ¬ Risk rows W x i
  let T (i : Fin p) := univ.filter fun x => i ∈ S x
  have mem (i x) : x ∈ T i ↔ i ∈ column rows W x ∧ ¬Risk rows W x i := by simp [T,S]
  have hit (i x) (on : x ∈ T i) := mem_column.mp ((mem i x).mp on).1
  refine ⟨T,fun i x m => List.mem_toFinset.mpr (hit i x m).1,
    fun i x m => (hit i x m).2,?_,?_⟩
  · intro R s t start finish st same
    by_cases arr : Landing rows W s R
    · exact .inl arr
    right
    by_cases endpt : (both rows W t).Nonempty
    · exact .inr fun P arrow => ((mem R t).mp finish).2
        ⟨⟨s,((mem R s).mp start).1,st,same,arr⟩,endpt,P,arrow⟩
    exact .inl fun P m land => endpt ⟨P,mem_filter.mpr ⟨((mem P t).mp m).1,land⟩⟩
  have total : (∑ i, (T i).card) = ∑ x, (S x).card := by
    simp only [T,card_filter]
    rw [sum_comm]
    simp
  rw [total,add_comm]
  unfold count tally
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => card_filter_add_card_filter_not ..

theorem many (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M) :
    200*(∑ i, (rows i).length) < 197*M + 200*count rows (4*M/p) := by
  let W := 4*M/p
  obtain ⟨T,sub,dep,g,eq⟩ := prune rows W
  have low : 50*(∑ i, (rows i).length) < 33*M + 50*tally rows W :=
    lt_of_not_ge fun h => fail (unmarked ss meet safe free hn hp dense long upper h)
  have small : 40*(∑ i, (T i).card) < 13*M :=
    lt_of_not_ge fun h => fail (guarded_clean ss meet safe free hn hp dense long upper sub dep g h)
  change 200*(∑ i, (rows i).length) < 197*M + 200*count rows W
  omega

theorem many_alternative (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    Result n p M ∨ ∀ thin : Fin p → List (Fin n), (∀ i, (thin i).Sublist (rows i)) →
      LinearMeet thin → NoDirectedComparisonTriangle thin →
      200*(∑ i, (thin i).length) < 197*M + 200*count thin (4*M/p) := by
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

theorem risk_indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) {thin : Fin p → List (Fin n)}
    (sub : ∀ i, (thin i).Sublist (rows i)) (meet : LinearMeet thin)
    (safe : NoDirectedComparisonTriangle thin)
    (low : let M := ∑ i, (rows i).length
      197*M + 200*count thin (4*M/p) ≤ 200*∑ i, (thin i).length) :
    Result n p (∑ i, (rows i).length) := by
  rcases many_alternative ss free hn hp dense long with done|bad
  · exact done
  exact ((bad thin sub meet safe).not_ge low).elim

theorem risk_literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    {thin : Fin p → List (Fin n)}
    (sub : ∀ i, (thin i).Sublist (rows i)) (meet : LinearMeet thin)
    (safe : NoDirectedComparisonTriangle thin)
    (low : let M := ∑ i, (rows i).length
      197*M + 200*count thin (4*M/p) ≤ 200*∑ i, (thin i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long => risk_indexed ss free hn hp dense long sub meet safe low)

end OnlineReachabilityPreservers.Seat
