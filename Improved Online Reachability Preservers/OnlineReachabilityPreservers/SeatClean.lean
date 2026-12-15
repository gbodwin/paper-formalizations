import OnlineReachabilityPreservers.SeatColumn

/-! Necessary disjoint charges on each ordered restriction when full
cleaning at the original averages fails at cutoff eight. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset River
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ} {rows : Fin p → List (Fin n)}

def Obstruction (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  let W := 4*M/p
  ∃ k, Loss rows W k ∧
    300*tally rows W < 97*M + 300*∑ x, k x ∧
    300*(∑ i, (rows i).length) < 295*M + 300*∑ x, k x

theorem obstruction (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M) :
    Obstruction rows M := by
  let W := 4*M/p
  obtain ⟨S,k,ok,pay,eq⟩ := attain rows W
  have low : 50*(∑ i, (rows i).length) < 33*M + 50*tally rows W :=
    lt_of_not_ge fun h => fail (unmarked ss meet safe free hn hp dense long upper h)
  have high : 300*(∑ x, (S x).card) < 97*M :=
    lt_of_not_ge fun h => fail (double_clean ss meet safe free hn hp dense long upper S
      (fun x => (ok x).1) (fun x i hi j hj _ => (ok x).2 _ hi _ hj) h)
  change ∃ k, Loss rows W k ∧ 300*tally rows W < 97*M + 300*∑ x, k x ∧
    300*(∑ i, (rows i).length) < 295*M + 300*∑ x, k x
  exact ⟨k,pay,by omega,by omega⟩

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

def Small (rows : Fin p → List (Fin n)) (M : ℕ) :=
  ∀ k, Loss rows (4*M/p) k → 60*(∑ x, k x) ≤ M

theorem indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (limit : Small rows (∑ i, (rows i).length)) :
    Result n p (∑ i, (rows i).length) := by
  rcases alternative ss free hn hp dense long with done|bad
  · exact done
  obtain ⟨k,pay,_,large⟩ := bad rows (fun _ => List.Sublist.refl _) meet safe
  have := limit k pay
  omega

theorem literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (limit : Small rows (∑ i, (rows i).length)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long => indexed ss free meet safe hn hp dense long limit)

end OnlineReachabilityPreservers.Seat
