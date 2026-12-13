import OnlineReachabilityPreservers.RiverDouble

/-! Two necessary witnesses on every restriction. A matching is
disjoint in each column. Overlap counts occurrences, not paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M : ℕ} {rows : Fin p → List (Fin n)}

def DoubleObstruction (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  let W := 4*M/p
  let L := ∑ i, (rows i).length
  let F := tally rows W
  50*L < 33*M + 50*F ∧ 100*F < 97*M ∧
    300*F < 97*M + 300*overlap rows W ∧
    ∃ (a : Fin n → Finset (Fin p)) (f : Fin n → Fin p → Fin p),
      (∀ x, Matching (DoubleTurn rows W x) (column rows W x) (a x) (f x)) ∧
      300*F < 97*M + 600*∑ x, (a x).card

theorem double_obstruction (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M) :
    DoubleObstruction rows M := by
  classical
  let W := 4*M/p
  have low : 50*(∑ i, (rows i).length) < 33*M + 50*tally rows W :=
    lt_of_not_ge fun h => fail (unmarked ss meet safe free hn hp dense long upper h)
  have high : 100*tally rows W < 97*M :=
    lt_of_not_ge fun h => fail (frozen ss meet safe free hn hp dense long upper (.inl h))
  have small (S : Fin n → Finset (Fin p)) (sub : ∀ x, S x ⊆ column rows W x)
      (ok : ∀ x, ∀ i ∈ S x, ∀ j ∈ S x, j ≠ i → ¬DoubleTurn rows W x i j) :
      300*(∑ x, (S x).card) < 97*M :=
    lt_of_not_ge fun h => fail (double_clean ss meet safe free hn hp dense long upper S sub ok h)
  let S (x) := (column rows W x).filter fun i => ¬ Landing rows W x i
  have pure := small S (fun _ => filter_subset ..) fun _ _ hi _ hj _ turn =>
    (mem_filter.mp hj).2 (turn.landing (mem_filter.mp hi).1)
  have sum : overlap rows W + (∑ x, (S x).card) = tally rows W := by
    unfold overlap tally
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => card_filter_add_card_filter_not ..
  choose a f matching U sub paid ok using
    fun x => match_or_keep (DoubleTurn rows W x) (column rows W x)
  have count : tally rows W ≤ (∑ x, (U x).card) + 2*∑ x, (a x).card := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ => paid x
  have bound := small U sub ok
  refine ⟨low,high,?_,a,f,matching,?_⟩
  · change 300*tally rows W < 97*M + 300*overlap rows W
    omega
  · change 300*tally rows W < _
    omega

theorem double_alternative (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    Result n p M ∨ ∀ thin : Fin p → List (Fin n), (∀ i, (thin i).Sublist (rows i)) →
      LinearMeet thin → NoDirectedComparisonTriangle thin → DoubleObstruction thin M := by
  intro M
  by_cases small : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree (by decide) hn hp dense long small
    exact .inl ⟨v,hv,q,hq,out,nd,ok,by omega,hi,caps⟩
  by_cases done : Result n p M
  · exact .inl done
  refine .inr ?_
  intro thin sub meet safe
  exact double_obstruction (fun i => (sub i).nodup (ss i)) meet safe
    (localOrderAdmissible_of_sublist (half:=false) ss sub free)
    hn hp (by omega) (by omega) (sum_le_sum fun i _ => (sub i).length_le) done

theorem low_overlap (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    60*overlap rows (4*M/p) ≤ M → Result n p M := by
  intro M few
  rcases double_alternative ss free hn hp dense long with yes | no
  · exact yes
  obtain ⟨low,_,both,_⟩ := no rows (fun _ => List.Sublist.refl _) meet safe
  unfold M at few
  omega

def FewDouble (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  let W := 4*M/p
  ∀ (a : Fin n → Finset (Fin p)) (f : Fin n → Fin p → Fin p),
    (∀ x, Matching (DoubleTurn rows W x) (column rows W x) (a x) (f x)) →
    120*(∑ x, (a x).card) ≤ M

theorem few_double (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (limit : FewDouble rows (∑ i, (rows i).length)) :
    Result n p (∑ i, (rows i).length) := by
  rcases double_alternative ss free hn hp dense long with done|bad
  · exact done
  obtain ⟨low,_,_,a,f,pairs,large⟩ := bad rows (fun _ => List.Sublist.refl _) meet safe
  have := limit a f pairs
  omega

theorem distinct_few_double (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (limit : FewDouble rows (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long => few_double ss free meet safe hn hp dense long limit)

theorem distinct_low_overlap (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (limit : let M := ∑ i, (rows i).length
      60*overlap rows (4*M/p) ≤ M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long => low_overlap ss free meet safe hn hp dense long limit)

end OnlineReachabilityPreservers.River
