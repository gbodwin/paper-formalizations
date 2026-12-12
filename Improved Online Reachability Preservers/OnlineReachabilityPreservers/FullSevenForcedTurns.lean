import OnlineReachabilityPreservers.FullSevenReturnTriangle

/-! For two successive corners of a directed triangle at least one
minimum return must use the two specified rows of the triangle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}
namespace ForcedTurn
variable {R A : I} {x y z : V} {k : ℕ}

def Route (rows : I → List V) (R : I) (x y : V) (k : ℕ) : Prop :=
  ∃ l ≤ k, Nonempty (OtherRowWalk rows R x y l)

theorem one (ne : R ≠ A) (xy : Before rows A x y) : Route rows R x y 1 := by
  refine ⟨1,le_rfl,⟨fun i => if i = 0 then x else y,fun _ => A,rfl,rfl,?_⟩⟩
  intro i h
  have : i = 0 := by omega
  subst i
  exact ⟨ne.symm,xy⟩

theorem pref (ne : R ≠ A) (xy : x = y ∨ Before rows A x y)
    (tail : Route rows R y z k) : Route rows R x z (k+1) := by
  obtain ⟨l,le,⟨w⟩⟩ := tail
  rcases xy with rfl|xy
  · exact ⟨l,by omega,⟨w⟩⟩
  refine ⟨l+1,by omega,⟨(fun i => Nat.casesOn i x w.vertex), (fun i => Nat.casesOn i A w.row),rfl,w.last,?_⟩⟩
  intro i h
  cases i with
  | zero =>
    change A ≠ R ∧ Before rows A x (w.vertex 0)
    rw [w.first]
    exact ⟨ne.symm,xy⟩
  | succ i => exact w.step i (by omega)

theorem finishStep (ne : R ≠ A) (xy : Before rows A x y) {B : I}
    (avoid : R ≠ B) (yz : y = z ∨ Before rows B y z) : Route rows R x z 2 := by
  rcases yz with rfl|yz
  · obtain ⟨l,h,w⟩ := one ne xy
    exact ⟨l,by omega,w⟩
  exact pref ne (.inr xy) (one avoid yz)

theorem clash (short : NoShortOtherRowWalk rows 6) (xy : Before rows R x y)
    (small : k ≤ 5) (r : Route rows R x y k) : False := by
  obtain ⟨l,h,⟨w⟩⟩ := r
  exact (short (by omega) xy).false w

end ForcedTurn
open ForcedTurn

theorem fullSeven_forced_turn
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (free : BridgeFree (Before rows) 7)
    {P Q T A B C D : I} {x y z a b u v : V}
    (pq : P ≠ Q) (pt : P ≠ T) (qt : Q ≠ T)
    (ta : T ≠ A) (tb : T ≠ B) (qc : Q ≠ C) (qd : Q ≠ D)
    (yx : Before rows P y x) (xz : Before rows Q x z) (zy : Before rows T z y)
    (ya : Before rows A y a) (au : Before rows B a u)
    (uz : u = z ∨ Before rows T u z)
    (zb : Before rows C z b) (bv : Before rows D b v)
    (vx : v = x ∨ Before rows Q v x) :
    (A = P ∧ B = Q) ∨ (C = T ∧ D = P) := by
  have short : NoShortOtherRowWalk rows 6 :=
    noShortOtherRowWalk_of_fullFree_unique_le_six rows (@unique)
      (show BridgeFree (Before rows) 6 from fun _ h => free (by omega)) le_rfl
  have pb : P ≠ B := by
    rintro rfl
    rcases uz with rfl|uz
    · exact listBefore_ne zy (unique pt au.2.1 zy.1 yx.1 zy.2.1)
    have e := unique pt au.2.1 uz.1 yx.1 zy.2.1
    subst u
    exact (uz.2.2.trans zy.2.2).false
  have pc : P ≠ C := by
    rintro rfl
    exact listBefore_ne xz (unique pq yx.2.1 xz.1 zb.1 xz.2.1)
  by_cases dp : D = P
  · subst D
    right
    refine ⟨?_,rfl⟩
    by_contra ct
    change C ≠ T at ct
    rcases lt_trichotomy ((rows P).idxOf b) ((rows P).idxOf y) with lt|eq'|gt
    · exact clash short zy (by decide : 2 ≤ 5)
        (pref ct.symm (.inr zb) (one pt.symm ⟨bv.1,yx.1,lt⟩))
    · exact listBefore_ne zy (unique ct zb.1 zy.1 (by rw [← (List.idxOf_inj bv.1).mp eq']; exact zb.2.1)
        zy.2.1)
    · exact clash short zb (by decide : 2 ≤ 5)
        (pref ct (.inr zy) (one pc.symm ⟨yx.1,bv.1,gt⟩))
  by_cases ap : A = P
  · subst A
    left
    refine ⟨rfl,?_⟩
    by_contra bq
    change B ≠ Q at bq
    rcases lt_trichotomy ((rows P).idxOf a) ((rows P).idxOf x) with lt|eq|gt
    · have ax : Before rows P a x := ⟨ya.2.1,yx.2.1,lt⟩
      exact clash short ax (by decide : 5 ≤ 5)
        (pref pb (.inr au) (pref pt uz (pref pc (.inr zb) (finishStep (Ne.symm dp) bv pq vx))))
    · have e : a = x := (List.idxOf_inj ya.2.1).mp eq
      subst a
      exact clash short xz (by decide : 2 ≤ 5) (finishStep bq.symm au qt uz)
    · exact clash short xz (by decide : 3 ≤ 5) (pref pq.symm
        (.inr ⟨yx.2.1,ya.2.1,gt⟩) (finishStep bq.symm au qt uz))
  exact (fullSeven_forbid_two_landings (@unique) free pq pt qt (Ne.symm ap) pb pc (Ne.symm dp)
    ta qd yx xz zy ya au uz zb bv vx).elim

end OnlineReachabilityPreservers
