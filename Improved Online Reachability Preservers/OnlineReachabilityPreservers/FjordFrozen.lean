import OnlineReachabilityPreservers.FjordTail

/-! Failure at the starting averages forces all three classes to be
small after omitting one slot per row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fjord
open River Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ} {rows : Fin p → List (Fin n)}

def Barrier (rows : Fin p → List (Fin n)) (M : ℕ) : Prop :=
  let W := 4*M/p
  let F := tally rows W
  let D := overlap rows W
  DoubleObstruction rows M ∧ 300*D < 97*M ∧ 150*F < 97*M ∧
    300*completeMass rows W < 97*M + 300*F ∧ 100*completeMass rows W < 97*M

theorem obstruction (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬Result n p M) :
    Barrier rows M := by
  obtain ⟨K,eq,both,rest⟩ := partition ss meet safe free (4*M/p)
  have a := selection_bound ss hn hp dense long upper fail both
  have b := selection_bound ss hn hp dense long upper fail rest
  have c := tail_bound ss meet safe free hn hp dense long upper fail
  exact ⟨double_obstruction ss meet safe free hn hp dense long upper fail,a,by omega,c,by omega⟩

theorem alternative (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    Result n p M ∨ ∀ thin : Fin p → List (Fin n), (∀ i, (thin i).Sublist (rows i)) →
      LinearMeet thin → NoDirectedComparisonTriangle thin → Barrier thin M := by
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

theorem frozen (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length)
    {thin : Fin p → List (Fin n)} (sub : ∀ i, (thin i).Sublist (rows i))
    (meet : LinearMeet thin) (safe : NoDirectedComparisonTriangle thin) :
    let M := ∑ i, (rows i).length
    let W := 4*M/p
    (97*M ≤ 300*overlap thin W ∨ 97*M ≤ 150*tally thin W ∨ 97*M ≤ 100*completeMass thin W) →
      Result n p M := by
  intro M W gain
  rcases alternative ss free hn hp dense long with yes | no
  · exact yes
  obtain ⟨_,a,b,_,c⟩ := no thin sub meet safe
  exact (gain.elim a.not_ge (fun h => h.elim b.not_ge c.not_ge)).elim

end OnlineReachabilityPreservers.Fjord
