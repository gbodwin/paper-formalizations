import OnlineReachabilityPreservers.RiverContact

/-! A forced first step has to reach the later copy of the repeated path.
Its two remaining comparisons and the direct path give a crossing
return in the other direction on that repeated path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {P R : I} {s t : V}

/-- The first turn cannot stop before the entrance of the later piece.
Otherwise the remainder of the return and the prefix of the walk give
a five-step walk off P between two increasing points on P. -/
theorem jump (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (start : P = w.row 2) {z u v : V} {C D : I}
    (tu : Before rows P t u) (uv : Before rows C u v) (vz : Before rows D v z)
    (zs : Before rows R z s) (st : Before rows R s t) :
    P ≠ C ∧ P ≠ D ∧ (rows P).idxOf (w.vertex 2) ≤ (rows P).idxOf u := by
  have rp : R ≠ P := start ▸ (w.step 2 (by decide)).1.symm
  have pd : P ≠ D := by
    intro e
    rw [← e] at vz
    have := meet rp zs.1 vz.2.1 st.2.1 tu.1
    exact (zs.2.2.trans st.2.2).ne (congrArg (rows R).idxOf this)
  have pc : P ≠ C := by
    intro e
    rw [← e] at uv
    exact two_off meet safe free uv.2.1 tu.1 vz
      ⟨zs.1,st.2.1,zs.2.2.trans st.2.2⟩ pd.symm rp
  refine ⟨pc,pd,le_of_not_gt fun early => ?_⟩
  have entrance : w.vertex 2 ∈ rows P := by rw [start];exact (w.step 2 (by decide)).2.1
  have head : Route rows P s (w.vertex 2) 2 := by
    refine ⟨2,le_rfl,⟨w.vertex,w.row,w.first,rfl,fun j hj => ⟨?_,(w.step j (by omega)).2⟩⟩⟩
    intro eq
    have := triangle_free_repeat_gap (@meet) safe w (fun p => minimal p)
      hj (by decide) (eq.trans start)
    omega
  obtain ⟨l,h,⟨q⟩⟩ := pref pc (.inr uv) (pref pd (.inr vz) (pref rp.symm (.inr zs) head))
  exact (safe.noWalkSeven (@meet) free (by omega)
    (show Before rows P u (w.vertex 2) from ⟨tu.2.1,entrance,early⟩)).false q

end OnlineReachabilityPreservers.River

namespace OnlineReachabilityPreservers.River
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)}

/-- The other two comparisons and the river must close a second
crossing, now landing at the terminal itself. -/
def DoubleTurn (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) (R P : Fin p) : Prop :=
  ∀ z B C D, EightReturn rows R x z B C D → (rows R).idxOf z/W < (rows R).idxOf x/W →
    B = P ∧ ∃ u, Before rows P x u ∧ (rows P).idxOf x/W < (rows P).idxOf u/W ∧
      EightReturn rows P u x C D R

theorem double_turn (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7) {R P : Fin p} {s t : Fin n}
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (eq : w.row 2 = w.row 6) (start : P = w.row 2) (st : Before rows R s t)
    (same : (rows R).idxOf t/W = (rows R).idxOf s/W)
    (lt : (rows P).idxOf t/W < (rows P).idxOf (w.vertex 2)/W) :
    DoubleTurn rows W t R P := by
  intro z B C D ret far
  have zs : Before rows R z s :=
    ⟨ret.1,st.1,lt_of_not_ge fun le =>
      (far.trans_eq same).not_ge (Nat.div_le_div_right le)⟩
  have bp := (terminal_contact meet safe free w (fun q => minimal q)
    (a:=2) (by decide) eq ret zs).2.trans start.symm
  refine ⟨bp,?_⟩
  subst B
  obtain ⟨_,rp,_,_,u,v,tu,uv,vz⟩ := ret
  have ⟨pc,pd,after⟩ := jump meet safe free w (fun q => minimal q) start tu uv vz zs st
  exact ⟨u,tu,lt.trans_le (Nat.div_le_div_right after),
    tu.1,pc,pd,rp.symm,v,z,uv,vz,zs.1,st.2.1,zs.2.2.trans st.2.2⟩

end OnlineReachabilityPreservers.River
