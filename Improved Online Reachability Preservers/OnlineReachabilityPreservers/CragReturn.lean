import OnlineReachabilityPreservers.LastArcResidual

/-! A return from a common successor to just before one of its sources.
The other common successors will be tested in the entire linear family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crag
open Finset Detour LastArc HalfCrossing NarrowBudget AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a b c d e : Fin p} {x y z t v m : Fin n}

/-- A pair of incoming comparisons, with the earlier row on the left. -/
structure Peak (src : Fin p → List (Fin n)) (x y z : Fin n) (a j : Fin p) : Prop where
  left : Before src a x z
  right : Before src j y z
  early : a < j

/-- Return to a position strictly before x on a. Both return rows
are different from the two incoming rows. -/
structure Back (src : Fin p → List (Fin n)) (x z : Fin n) (a j : Fin p)
    (v m : Fin n) (d e : Fin p) : Prop where
  first : Before src d z v
  next : Before src e v m
  land : Before src a m x
  de : d ≠ e
  da : d ≠ a
  ea : e ≠ a
  dj : d ≠ j
  ej : e ≠ j

def Reversible (src : Fin p → List (Fin n)) (x z : Fin n) (a j : Fin p) :=
  ∃ v m d e, Back src x z a j v m d e

theorem reversible (one : Unique src) (sub : ∀ i, (rows i).Sublist (src i))
    (ready : Ready src rows W 2) (on : z ∈ rows j) (step : Step src rows W a x z) :
    Reversible src x z a j := by
  obtain ⟨m,l,S,path,nd,len,hit,lt,dead,_⟩ := ready step.1.2.1
  have mx : Before src a m x :=
    ⟨hit,(sub a).subset step.1.1,lt_of_not_ge fun h =>
      lt.not_ge (step.2.symm.trans_le (Nat.div_le_div_right h))⟩
  have off {r : Fin p} {w : Fin n} (h : w ∈ rows r) : r ∉ l := by
    intro mem
    rw [dead r mem] at h
    contradiction
  have oa := off step.1.1
  have oj := off on
  have mz : m ≠ z := fun eq => lt.ne (by rw [eq])
  cases path.route with
  | nil => exact (mz rfl).elim
  | @cons d _ v _ _ zv tail =>
    cases tail with
    | nil => exact (mz (one (show d ≠ a from Ne.symm (by simpa using oa)) zv.2.1 hit zv.1
        ((sub a).subset step.1.2.1))).elim
    | @cons e _ _ _ ls vm rest =>
      have emp : ls = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst ls
      cases rest
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_cons,List.nodup_nil,
        not_false_eq_true,and_true] at oa oj nd
      exact ⟨v,m,d,e,zv,vm,mx,nd,Ne.symm oa.1,Ne.symm oa.2,Ne.symm oj.1,Ne.symm oj.2⟩

theorem exclude (free : HalfBridgeFree (Before src) 6)
    (u : Before src a x y) (w : Before src b y t) (s : Before src c x t)
    (ab : a ≠ b) (ac : a ≠ c) (lt : b < c) : False :=
  free (by decide) (threeListBridge ab ac.symm lt.ne' u w s) lt

end OnlineReachabilityPreservers.Crag
