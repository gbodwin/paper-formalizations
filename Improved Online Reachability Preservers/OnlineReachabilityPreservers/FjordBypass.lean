import OnlineReachabilityPreservers.RiverOverlap

/-! At full cutoff eight a terminal return forces a repeat at positions
two and six. A return entering the start rules out those positions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fjord
open River ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {V I : Type*} [DecidableEq V] {rows : I → List V} {R : I} {s t : V}

theorem incoming (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (eq : w.row 2 = w.row 6) (st : Before rows R s t) {z : V} {B C D : I}
    (ret : EightReturn rows R z s B C D) (tz : Before rows R t z) : False := by
  let P := w.row 2
  have rp : R ≠ P := (w.step 2 (by decide)).1.symm
  have back : Before rows P t (w.vertex 2) := by
    have h := (shortest_otherRowWalk w (fun q => minimal q)).2 2 6
      (by decide) (by decide) eq
    change Before rows (w.row 6) (w.vertex 7) (w.vertex 2) at h
    rw [← eq,w.last] at h
    exact h
  obtain ⟨_,_,_,_,u,v,zu,uv,vs⟩ := ret
  have pb : P ≠ B := by
    intro e
    rw [← e] at zu
    exact one_off meet back.1 zu.1 tz rp
  have pc : P ≠ C := by
    intro e
    rw [← e] at uv
    exact two_off meet safe free back.1 uv.1 tz zu rp pb.symm
  have pd : P ≠ D := by
    intro e
    rw [← e] at vs
    exact one_off meet vs.2.1 back.1 st rp
  have head : Route rows P s (w.vertex 2) 2 := by
    refine ⟨2,le_rfl,⟨w.vertex,w.row,w.first,rfl,fun j hj => ⟨?_,(w.step j (by omega)).2⟩⟩⟩
    intro h
    have := triangle_free_repeat_gap (@meet) safe w (fun q => minimal q) hj (by decide) h
    omega
  obtain ⟨l,le,⟨q⟩⟩ := pref rp.symm (.inr tz) (pref pb (.inr zu)
    (pref pc (.inr uv) (pref pd (.inr vs) head)))
  exact (safe.noWalkSeven (@meet) free (by omega) back).false q

theorem incompatible (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    {a : ℕ} (ha : a ≤ 2) (eq : w.row a = w.row (a+4)) (st : Before rows R s t)
    {y z : V} {B C D E F G : I}
    (out : EightReturn rows R t y B C D) (ys : Before rows R y s)
    (arr : EightReturn rows R z s E F G) (tz : Before rows R t z) : False := by
  have top := (terminal_contact (@meet) safe free w (fun q => minimal q) ha eq out ys).1
  subst a
  exact incoming (@meet) safe free w (fun q => minimal q) eq st arr tz

end OnlineReachabilityPreservers.Fjord
