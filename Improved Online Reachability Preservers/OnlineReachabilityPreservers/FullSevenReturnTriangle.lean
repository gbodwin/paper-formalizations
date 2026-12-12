import OnlineReachabilityPreservers.FullSevenLanding
import OnlineReachabilityPreservers.HalfSixComparisonTriangles

/-! Two early return landings cannot coexist around a directed triangle. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}

/-- Starting at y, return along two inactive rows to T no later than z,
move to z, return along two inactive rows to Q no later than x, move to x.
A repeat in the resulting walk would itself expose a shortcut. -/
theorem fullSeven_forbid_two_landings
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (free : BridgeFree (Before rows) 7)
    {P Q T A B C D : I} {x y z a b u v : V}
    (pq : P ≠ Q) (pt : P ≠ T) (qt : Q ≠ T)
    (pa : P ≠ A) (pb : P ≠ B) (pc : P ≠ C) (pd : P ≠ D)
    (ta : T ≠ A) (qd : Q ≠ D)
    (yx : Before rows P y x) (xz : Before rows Q x z) (zy : Before rows T z y)
    (ya : Before rows A y a) (au : Before rows B a u)
    (uz : u = z ∨ Before rows T u z)
    (zb : Before rows C z b) (bv : Before rows D b v)
    (vx : v = x ∨ Before rows Q v x) : False := by
  have six : BridgeFree (Before rows) 6 := fun _ h => free (by omega)
  have lower {l : ℕ} (w : OtherRowWalk rows P y x l) : 6 ≤ l := by
    by_contra! bad
    exact (noShortOtherRowWalk_of_fullFree_unique_le_six rows (@unique) six le_rfl
      (by omega) yx).false w
  rcases uz with rfl | uz
  · rcases vx with rfl | vx
    · have w : OtherRowWalk rows P y v 4 := by
        refine ⟨fun i => ![y,a,u,b,v] ⟨i%5,by omega⟩,
          fun i => ![A,B,C,D] ⟨i%4,by omega⟩,rfl,rfl,?_⟩
        intro i h
        interval_cases i
        exacts [⟨pa.symm,ya⟩,⟨pb.symm,au⟩,⟨pc.symm,zb⟩,⟨pd.symm,bv⟩]
      exact (by decide : ¬ 6 ≤ 4) (lower w)
    have w : OtherRowWalk rows P y x 5 := by
      refine ⟨fun i => ![y,a,u,b,v,x] ⟨i%6,by omega⟩,
        fun i => ![A,B,C,D,Q] ⟨i%5,by omega⟩,rfl,rfl,?_⟩
      intro i h
      interval_cases i
      exacts [⟨pa.symm,ya⟩,⟨pb.symm,au⟩,⟨pc.symm,zb⟩,⟨pd.symm,bv⟩,⟨pq.symm,vx⟩]
    exact (by decide : ¬ 6 ≤ 5) (lower w)
  rcases vx with rfl | vx
  · have w : OtherRowWalk rows P y v 5 := by
      refine ⟨fun i => ![y,a,u,z,b,v] ⟨i%6,by omega⟩,
        fun i => ![A,B,T,C,D] ⟨i%5,by omega⟩,rfl,rfl,?_⟩
      intro i h
      interval_cases i
      exacts [⟨pa.symm,ya⟩,⟨pb.symm,au⟩,⟨pt.symm,uz⟩,⟨pc.symm,zb⟩,⟨pd.symm,bv⟩]
    exact (by decide : ¬ 6 ≤ 5) (lower w)
  let w : OtherRowWalk rows P y x 6 := by
    refine ⟨fun i => ![y,a,u,z,b,v,x] ⟨i%7,by omega⟩,
      fun i => ![A,B,T,C,D,Q] ⟨i%6,by omega⟩,rfl,rfl,?_⟩
    intro i h
    interval_cases i
    exacts [⟨pa.symm,ya⟩,⟨pb.symm,au⟩,⟨pt.symm,uz⟩,⟨pc.symm,zb⟩,⟨pd.symm,bv⟩,⟨pq.symm,vx⟩]
  obtain ⟨i,j,lt,inside,same⟩ :=
    shortest_otherRowWalk_exists_repeat w (fun h => lower h) free yx (by decide)
  obtain ⟨_,rfl,room⟩ := shortest_otherRowWalk_repeat_shape_seven w (fun h => lower h)
    (@unique) free yx (by decide) lt inside same
  interval_cases i
  · change A = C at same
    exact listBefore_ne zy (unique ta zy.1 (same.symm ▸ zb.1) zy.2.1 ya.1)
  · have back := (shortest_otherRowWalk w (fun h => lower h)).2 _ _ lt inside same
    change Before rows D v a at back
    change B = D at same
    subst B
    have vu : Before rows D v u := ⟨back.1,au.2.1,back.2.2.trans au.2.2⟩
    have vz : Before rows Q v z := ⟨vx.1,xz.2.1,vx.2.2.trans xz.2.2⟩
    have short : OtherRowWalk rows Q v z 2 := by
      refine ⟨fun k => ![v,u,z] ⟨k%3,by omega⟩,fun k => ![D,T] ⟨k%2,by omega⟩,rfl,rfl,?_⟩
      intro k h
      interval_cases k
      exacts [⟨qd.symm,vu⟩,⟨qt.symm,uz⟩]
    exact (noShortOtherRowWalk_of_fullFree_unique_le_six rows (@unique) six le_rfl
      (by decide) vz).false short
  · exact qt same.symm

end OnlineReachabilityPreservers
