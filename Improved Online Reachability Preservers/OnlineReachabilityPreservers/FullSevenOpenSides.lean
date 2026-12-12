import OnlineReachabilityPreservers.FullSevenOpenTurn

/-! Rows of an open triangle determine whole sets of possible corners. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OpenTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}
    {P Q T : I} {x y z : V}

/-- The label y belongs to the incoming and outgoing rows but misses the third. -/
def Corner (rows : I → List V) (T P Q : I) (y : V) : Prop :=
  y ∈ rows T ∧ y ∈ rows P ∧ y ∉ rows Q

structure Open (rows : I → List V) (T P Q : I) (y x z : V) : Prop where
  tp : T ≠ P
  tq : T ≠ Q
  pq : P ≠ Q
  yx : Before rows P y x
  xz : Before rows Q x z
  zy : Before rows T z y
  yq : y ∉ rows Q
  xt : x ∉ rows T
  zp : z ∉ rows P

theorem Open.rot (h : Open rows T P Q y x z) : Open rows Q T P z y x :=
  ⟨h.tq.symm,h.pq.symm,h.tp,h.zy,h.yx,h.xz,h.zp,h.yq,h.xt⟩

theorem Open.corner (h : Open rows T P Q y x z) : Corner rows T P Q y :=
  ⟨h.zy.2.1,h.yx.1,h.yq⟩

theorem Open.replace (h : Open rows T P Q y x z) (free : BridgeFree (Before rows) 7)
    {u : V} (hu : Corner rows T P Q u) : Open rows T P Q u x z := by
  obtain ⟨tp,tq,pq,yx,xz,zy,yq,xt,zp⟩ := h
  have ux : Before rows P u x := by
    rcases compareOn hu.2.1 yx.2.1 with ux|e|xu
    · exact ux
    · exact (hu.2.2 (e.symm ▸ xz.1)).elim
    rcases compareOn hu.1 zy.1 with uz|e|zu
    · exact (clash free xz (pref (.inr xu) (one uz) (by freshRows)) (by freshRows) (by simp)).elim
    · exact (hu.2.2 (e.symm ▸ xz.2.1)).elim
    exact (clash free xu (pref (.inr xz) (one zu) (by freshRows)) (by freshRows) (by simp)).elim
  refine ⟨tp,tq,pq,ux,xz,?_,hu.2.2,xt,zp⟩
  rcases compareOn zy.1 hu.1 with zu|e|uz
  · exact zu
  · exact (hu.2.2 (e ▸ xz.2.1)).elim
  exact (clash free uz (pref (.inr ux) (one xz) (by freshRows)) (by freshRows) (by simp)).elim

def Forced (rows : I → List V) (F : I × V → I × I) (T P Q : I) : Prop :=
  ∀ y, Corner rows T P Q y → F (T,y) = (P,Q)

theorem exists_forced (rows : I → List V) (free : BridgeFree (Before rows) 7) :
    ∃ F : I × V → I × I, ∀ ⦃T P Q y x z⦄, Open rows T P Q y x z →
      Forced rows F T P Q ∨ Forced rows F Q T P := by
  classical
  have pick (t : I × V) : ∃ f : I × I, ∀ ⦃P Q x z⦄, Open rows t.1 P Q t.2 x z →
      ∃ a u, Open rows t.1 f.1 f.2 t.2 a u ∧ (u = z ∨ Before rows t.1 u z) := by
    let hit (j : ℕ) := ∃ P Q x z, Open rows t.1 P Q t.2 x z ∧ (rows t.1).idxOf z = j
    by_cases ok : ∃ j, hit j
    · obtain ⟨A,B,a,u,h,e⟩ := Nat.find_spec ok
      refine ⟨(A,B),?_⟩
      intro P Q x z g
      refine ⟨a,u,h,?_⟩
      have le := e.trans_le (Nat.find_min' ok ⟨P,Q,x,z,g,rfl⟩)
      rcases le.eq_or_lt with eq|lt
      · exact .inl ((List.idxOf_inj h.zy.1).mp eq)
      exact .inr ⟨h.zy.1,g.zy.1,lt⟩
    exact ⟨(t.1,t.1),fun P Q x z g => (ok ⟨_,P,Q,x,z,g,rfl⟩).elim⟩
  choose F spec using pick
  refine ⟨F,?_⟩
  intro T P Q y x z h
  by_contra! both
  unfold Forced at both
  push Not at both
  obtain ⟨⟨y',hy,ny⟩,z',hz,nz⟩ := both
  have g := ((h.replace free hy).rot.replace free hz).rot.rot
  obtain ⟨a,u,left,uz⟩ := spec (T,y') g
  obtain ⟨b,v,right,vx⟩ := spec (Q,z') g.rot
  rcases open_forced_turn free g.pq g.tp.symm g.tq.symm left.tp left.tq left.pq
      right.tp right.tq right.pq g.yx g.xz g.zy left.yx left.xz uz right.yx right.xz vx
      g.zp g.yq left.yq left.xt right.yq with l|r
  · exact ny (Prod.ext l.1 l.2)
  exact nz (Prod.ext r.1 r.2)

end OnlineReachabilityPreservers.OpenTurn
