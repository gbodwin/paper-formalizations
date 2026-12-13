import OnlineReachabilityPreservers.RiverMatching

/-! A necessary obstruction for failure of the original-average
conclusion. Matchings use incidences at the same vertex, so different
vertices may use the same path labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ} {rows : Fin p → List (Fin n)}

def Result (n p M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
    (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧ M ≤ 512*∑ i, (out i).length ∧
    (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out

def Obstruction (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  let W := 4*M/p
  let L := ∑ i, (rows i).length
  let F := tally rows W
  50*L < 33*M + 50*F ∧ 100*F < 97*M ∧
    ∃ (a : Fin n → Finset (Fin p)) (f : Fin n → Fin p → Fin p),
      (∀ x, Matching (Forced rows W x) (column rows W x) (a x) (f x)) ∧
      60*L < 59*M + 120*∑ x, (a x).card

theorem obstruction (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M) :
    Obstruction rows M := by
  let W := 4*M/p
  let L := ∑ i, (rows i).length
  have low : 50*L < 33*M + 50*tally rows W :=
    lt_of_not_ge fun h => fail (unmarked ss meet safe free hn hp dense long upper h)
  have no : ¬Test rows M := fun h => fail (frozen ss meet safe free hn hp dense long upper h)
  choose a f matching U sub paid safeU using match_column rows W
  have count : tally rows W ≤ (∑ x, (U x).card) + 2*∑ x, (a x).card := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun x _ => paid x
  have small : 300*(∑ x, (U x).card) < 97*M :=
    lt_of_not_ge fun h => no (.inr ⟨U,sub,safeU,h⟩)
  refine ⟨low,lt_of_not_ge fun h => no (.inl h),a,f,matching,?_⟩
  change 60*L < _
  omega

/-- Each failure would need both an intermediate proportion of crossings
and a large matching on every sufficiently large triangle-free restriction. -/
theorem alternative (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    Result n p M ∨ ∀ thin : Fin p → List (Fin n), (∀ i, (thin i).Sublist (rows i)) →
      LinearMeet thin → NoDirectedComparisonTriangle thin → Obstruction thin M := by
  intro M
  by_cases small : M ≤ 8*max n p
  · obtain ⟨v,hv,q,hq,out,nd,ok,lo,hi,caps⟩ :=
      regularization_list_frozen_low_mass rows ss free.halfFree (by decide) hn hp dense long small
    exact .inl ⟨v,hv,q,hq,out,nd,ok,by omega,hi,caps⟩
  by_cases done : Result n p M
  · exact .inl done
  refine .inr ?_
  intro thin sub meet safe
  exact obstruction (fun i => (sub i).nodup (ss i)) meet safe
    (localOrderAdmissible_of_sublist (half:=false) ss sub free)
    hn hp (by omega) (by omega) (sum_le_sum fun i _ => (sub i).length_le) done

def Few (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  let W := 4*M/p
  ∀ (a : Fin n → Finset (Fin p)) (f : Fin n → Fin p → Fin p),
    (∀ x, Matching (Forced rows W x) (column rows W x) (a x) (f x)) →
    120*(∑ x, (a x).card) ≤ M

theorem few (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (limit : Few rows (∑ i, (rows i).length)) :
    Result n p (∑ i, (rows i).length) := by
  rcases alternative ss free hn hp dense long with done|bad
  · exact done
  obtain ⟨_,_,a,f,pairs,large⟩ := bad rows (fun _ => List.Sublist.refl _) meet safe
  have := limit a f pairs
  omega

theorem distinct_few (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (limit : Few rows (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long => few ss free meet safe hn hp dense long limit)

end OnlineReachabilityPreservers.River
