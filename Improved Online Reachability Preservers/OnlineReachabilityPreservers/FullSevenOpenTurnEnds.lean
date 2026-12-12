import OnlineReachabilityPreservers.FullSevenRainbowRoute

/-! The first and last rows of a detour around an open triangle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OpenTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}
    {P Q T A B C D : I} {x y z a b u v : V}

scoped macro "freshRows" : tactic => `(tactic|
  (simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
   repeat' first | assumption | (apply Ne.symm; assumption) | apply And.intro))

theorem last (step : x = y ∨ Before rows A x y) : Route rows x y [A] := by
  rcases step with rfl|step
  · exact ⟨0,fun _ => x,fun _ => A,by simp,rfl,rfl,by intros; omega,by intros; omega,by intros; omega⟩
  exact one step

theorem chain (xy : Before rows P x y) (yz : Before rows P y z) : Before rows P x z :=
  ⟨xy.1,yz.2.1,xy.2.2.trans yz.2.2⟩

theorem compareOn (hx : x ∈ rows P) (hy : y ∈ rows P) :
    Before rows P x y ∨ x = y ∨ Before rows P y x := by
  rcases lt_trichotomy ((rows P).idxOf x) ((rows P).idxOf y) with l|e|g
  · exact .inl ⟨hx,hy,l⟩
  · exact .inr (.inl ((List.idxOf_inj hx).mp e))
  exact .inr (.inr ⟨hy,hx,g⟩)

theorem final_row (free : BridgeFree (Before rows) 7)
    (pt : P ≠ T) (pc : P ≠ C) (zy : Before rows T z y)
    (zb : Before rows C z b) (yx : Before rows P y x) (bv : Before rows P b v) :
    C = T := by
  by_contra ct
  rcases compareOn bv.1 yx.1 with by'|rfl|yb
  · exact clash free zy (pref (.inr zb) (one by') (by freshRows)) (by freshRows) (by simp)
  · exact clash free zy (one zb) (by freshRows) (by simp)
  exact clash free zb (pref (.inr zy) (one yb) (by freshRows)) (by freshRows) (by simp)

theorem middle_row (free : BridgeFree (Before rows) 7)
    (pq : P ≠ Q) (aq : A ≠ Q) (yx : Before rows P y x)
    (ya : Before rows A y a) (au : Before rows Q a u) (xz : Before rows Q x z) :
    A = P := by
  by_contra ap
  rcases compareOn au.1 xz.1 with ax|rfl|xa
  · exact clash free yx (pref (.inr ya) (one ax) (by freshRows)) (by freshRows) (by simp)
  · exact clash free yx (one ya) (by freshRows) (by simp)
  exact clash free ya (pref (.inr yx) (one xa) (by freshRows)) (by freshRows) (by simp)

theorem start_before (free : BridgeFree (Before rows) 7)
    (pq : P ≠ Q) (pt : P ≠ T) (pb : P ≠ B) (qb : Q ≠ B) (qt : Q ≠ T) (tb : T ≠ B)
    (yx : Before rows P y x) (xz : Before rows Q x z)
    (ya : Before rows P y a) (au : Before rows B a u) (uz : u = z ∨ Before rows T u z) :
    Before rows P a x := by
  rcases compareOn ya.2.1 yx.2.1 with ax|rfl|xa
  · exact ax
  · exact (clash free xz (pref (.inr au) (last uz) (by freshRows)) (by freshRows) (by simp)).elim
  exact (clash free xz (pref (.inr xa) (pref (.inr au) (last uz)
        (by freshRows)) (by freshRows)) (by freshRows) (by simp)).elim

end OnlineReachabilityPreservers.OpenTurn
