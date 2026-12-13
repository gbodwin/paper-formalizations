import OnlineReachabilityPreservers.TurnSeparator
import OnlineReachabilityPreservers.TurnNarrow

/-! Small sets of separating occurrences for every large choice of sublists.
The entrances are always tested on the original paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair.Turn
open Finset Comparison TerminalCut RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p t r k h : ℕ} {rows : Family n p}

def Barriers (rows : Family n p) (t r : ℕ) : Prop :=
  ∀ pool : Family n p, (∀ i, (pool i).Sublist (rows i)) → mass rows ≤ r * mass pool →
    ∃ marks : Family n p, (∀ i, (marks i).Sublist (pool i)) ∧ r*mass marks < mass pool ∧
      ∀ v, Hits (Possible rows t v) (active pool v) (active marks v)

theorem extract (no : ¬ Barriers rows t r) :
    ∃ keep : Family n p, (∀ i, (keep i).Sublist (rows i)) ∧
      mass rows ≤ (r*r)*mass keep ∧ Recent rows keep t 0 := by
  classical
  unfold Barriers at no
  push Not at no
  obtain ⟨pool,part,large,none⟩ := no
  obtain ⟨keep,inc,recent,hit⟩ := pivot rows pool t
  have high : mass pool ≤ r*mass keep := by
    by_contra! lt
    obtain ⟨v,hv⟩ := none keep inc lt
    exact hv (hit v)
  refine ⟨keep,fun i => (inc i).trans (part i),?_,recent⟩
  rw [mul_assoc]
  exact large.trans (Nat.mul_le_mul_left _ high)

theorem short_easy (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (large : 5 ≤ k) (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass rows)
    (no : ¬ Barriers rows 2 r) : Clean n p k (mass rows) (shortCost 0 (r*r)) := by
  obtain ⟨_,inc,big,good⟩ := extract no
  exact indexed ss free large hn hp pos inc big good

theorem narrow_easy (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+4))
    (large : 3 ≤ h) (hn : 0 < n) (hp : 0 < p) (few : p^3 ≤ n^2)
    (pos : 0 < mass rows) (no : ¬ Barriers rows 4 r) :
    Clean n p (h+4) (mass rows) (narrowCost h 0 (r*r)) := by
  obtain ⟨_,inc,big,good⟩ := extract no
  exact narrow ss free large hn hp few pos inc big good

/-- In particular, if the river and the incoming label both survive
outside the marks, there is a marked label strictly between them. -/
theorem between {v : Fin n} {pool marks : Family n p} {R i : Fin p}
    (hit : Hits (Possible rows t v) (active pool v) (active marks v))
    (use : v ∈ pool i) (away : v ∉ marks i) (off : v ∉ marks R)
    (entrance : Possible rows t v i R) :
    ∃ j, v ∈ marks j ∧ R < j ∧ j < i := by
  obtain ⟨j,m,lt,top⟩ := hit i (mem_filter.mpr ⟨mem_univ _,use⟩) (fun h => away (mem_filter.mp h).2)
  have on : v ∈ marks j := (mem_filter.mp m).2
  exact ⟨j,on,lt_of_le_of_ne (top R entrance) (fun e => off (e.symm ▸ on)),lt⟩

end OnlineReachabilityPreservers.WindowPair.Turn
