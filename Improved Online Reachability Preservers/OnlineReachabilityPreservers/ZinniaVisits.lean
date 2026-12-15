import OnlineReachabilityPreservers.ZinniaEarlier

/-! Characterize the only possible earlier visit, including its order and position. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

abbrev Place (n p : ℕ) := Fin p × Fin n
abbrev Ends (n : ℕ) := Fin n × Fin n

def Visit (rows : Fin p → List (Fin n)) (e : Ends n) (q : Place n p) : Prop :=
  ∃ (t : Corner rows) (b : Fin p), Step t e.1 ∧ Mixed t b e.2 ∧ (t.i,t.y) = q

noncomputable def visits (rows : Fin p → List (Fin n)) (e : Ends n) :=
  univ.filter (Visit rows e)

theorem missing {e : Ends n} {q : Place n p} (h : Visit rows e q)
    (one : Unique rows) (free : HalfBridgeFree (Before rows) 6) :
    ¬ ∃ a, Before rows a e.1 e.2 := by
  obtain ⟨t,b,s,m,_⟩ := h
  rintro ⟨a,g⟩
  exact forward s m one (five free) g

variable {t : Corner rows} {u v w : Fin n} {a b d : Fin p}

theorem forced (s : Step t u) (m : Mixed t b v) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (ad : a ≠ d) (yw : t.y ≠ w)
    (uw : Before rows a u w) (wv : Before rows d w v) (lt : d < b) :
    t.k = d ∧ t.j < t.k ∧ Before rows t.k v t.z ∧ t.x ≠ u := by
  have k := earlier s m one free ad yw uw wv lt
  subst d
  obtain ⟨_,zv,kb⟩ := m.separate one
  have vz : Before rows t.k v t.z := by
    rcases listBefore_total (paths := rows) (i := t.k) wv.2.1 t.zx.1 zv.symm with l|l
    · exact l
    exact (free (by decide) (threeListBridge t.jk m.jb.symm kb.symm t.yz l m.step) lt).elim
  have order : t.j < t.k := lt_of_le_of_ne (le_of_not_gt fun e =>
    free (by decide) (threeListBridge kb.symm m.jb t.jk m.step vz t.yz) e) t.jk
  refine ⟨rfl,order,vz,fun xu => ?_⟩
  subst u
  exact from_start m one (five free) ad yw uw wv lt

end OnlineReachabilityPreservers.Zinnia
