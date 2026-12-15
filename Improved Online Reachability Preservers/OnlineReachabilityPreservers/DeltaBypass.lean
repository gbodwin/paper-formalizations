import OnlineReachabilityPreservers.BayCleaning

/-! The two sides of a repeated path in a shortest seven-step walk.
The alternative return can use any external labels, even labels of the walk. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Delta
open River
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}
  {P R : I} {s t u v x y : V}

/-- A three-step route starting at u and landing strictly before v. -/
def Left (rows : I → List V) (P : I) (u v : V) :=
  ∃ z B C D, EightReturn rows P u z B C D ∧ Before rows P z v

/-- A three-step route starting strictly after u and landing at v. -/
def Right (rows : I → List V) (P : I) (u v : V) :=
  ∃ z B C D, Before rows P u z ∧ EightReturn rows P z v B C D

theorem interior (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (st : Before rows R s t)
    (ret : Left rows (w.row 1) (w.vertex 1) (w.vertex 6)) : False := by
  obtain ⟨z,B,C,D,h,zv⟩ := ret
  have back := h
  obtain ⟨_,_,_,_,q,r,uq,qr,rz⟩ := h
  have a := (w.step 0 (by decide)).2
  rw [w.first] at a
  have b := (w.step 6 (by decide)).2
  change Before rows _ _ (w.vertex 7) at b
  rw [w.last] at b
  have br : B ≠ R := by
    rintro rfl
    exact one_off meet st.1 uq.1 a (w.step 0 (by decide)).1
  have cr : C ≠ R := by
    rintro rfl
    exact two_off meet safe free st.1 qr.1 a uq (w.step 0 (by decide)).1 br
  have dr : D ≠ R := by
    rintro rfl
    exact two_off meet safe free rz.2.1 st.2.1 zv b (w.step 1 (by decide)).1
      (w.step 6 (by decide)).1
  obtain ⟨q'⟩ := w.replace_five (a:=1) (by decide) back br cr dr zv
  exact (by decide : ¬ 7 ≤ 6) (minimal q')

theorem terminal (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (st : Before rows R s t) (eq : w.row 2 = w.row 6)
    (ret : Left rows (w.row 2) (w.vertex 2) (w.vertex 7)) : False := by
  obtain ⟨z,B,C,D,h,zv⟩ := ret
  have back := h
  obtain ⟨_,_,_,_,q,r,uq,qr,rz⟩ := h
  have tip := st.2.1
  rw [← w.last] at tip
  have pr := (w.step 2 (by decide)).1
  have vu := (shortest_otherRowWalk w (fun q => minimal q)).2 2 6
    (by decide) (by decide) eq
  rw [← eq] at vu
  have br : B ≠ R := by
    rintro rfl
    exact one_off meet tip uq.1 vu pr
  have dr : D ≠ R := by
    rintro rfl
    exact one_off meet rz.2.1 tip zv pr
  have cr : C ≠ R := by
    rintro rfl
    exact two_off meet safe free tip qr.1 vu uq pr br
  obtain ⟨q'⟩ := w.replace_five (a:=2) (by decide) back br cr dr zv
  exact (by decide : ¬ 7 ≤ 6) (minimal q')

open ForcedTurn

theorem initial (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (st : Before rows R s t) (eq : w.row 0 = w.row 4)
    (ret : Right rows (w.row 0) (w.vertex 0) (w.vertex 5)) : False := by
  obtain ⟨z,B,C,D,uz,_,_,_,_,q,r,zq,qr,rv⟩ := ret
  have tip := st.1
  rw [← w.first] at tip
  have pr := (w.step 0 (by decide)).1
  have vu := (shortest_otherRowWalk w (fun q => minimal q)).2 0 4
    (by decide) (by decide) eq
  rw [← eq] at vu
  have br : B ≠ R := by
    rintro rfl
    exact one_off meet tip zq.1 uz pr
  have cr : C ≠ R := by
    rintro rfl
    exact two_off meet safe free tip qr.1 uz zq pr br
  have dr : D ≠ R := by
    rintro rfl
    exact one_off meet rv.2.1 tip vu pr
  have path := finishStep (w.step 5 (by decide)).1.symm (w.step 5 (by decide)).2
    (w.step 6 (by decide)).1.symm (.inr (w.step 6 (by decide)).2)
  have route : Route rows R (w.vertex 0) (w.vertex 7) 6 :=
    pref pr.symm (.inr uz) (pref br.symm (.inr zq) (pref cr.symm (.inr qr)
      (pref dr.symm (.inr rv) path)))
  rw [w.first,w.last] at route
  obtain ⟨l,le,⟨q'⟩⟩ := route
  have := minimal q'
  omega

theorem no_repeat (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 7)
    (w : OtherRowWalk rows R s t 7) (minimal : ∀ {l}, OtherRowWalk rows R s t l → 7 ≤ l)
    (st : Before rows R s t) {a : ℕ} (ha : a ≤ 2) (eq : w.row a = w.row (a+4))
    (left : Left rows (w.row a) (w.vertex a) (w.vertex (a+5)))
    (right : Right rows (w.row a) (w.vertex a) (w.vertex (a+5))) : False := by
  interval_cases a
  · exact initial meet safe free w (fun q => minimal q) st eq right
  · exact interior meet safe free w (fun q => minimal q) st left
  exact terminal meet safe free w (fun q => minimal q) st eq left

end OnlineReachabilityPreservers.Delta
