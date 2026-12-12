import OnlineReachabilityPreservers.HalfSixMixedSample

/-! Two triangles based on disjoint pairs of a common row use disjoint cells. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset ForcedTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}
  {P Q T : I} {x y z a b : V} {U W : Finset (I × V)}

def Anchored (rows : I → List V) (U : Finset (I × V)) (P : I) (x y : V) : Prop :=
  ∀ t ∈ U, ∃ v, (v=x ∨ v=y) ∧ v ∈ rows P ∧ v ∈ rows t.1 ∧ (P=t.1 → v=t.2)

omit [DecidableEq I] [DecidableEq V] in
theorem Anchored.swap (h : Anchored rows U P x y) : Anchored rows U P y x := by
  intro t ht
  obtain ⟨v,hv,rest⟩ := h t ht
  exact ⟨v,hv.symm,rest⟩

omit [DecidableEq V] in
theorem Anchored.disjoint (h : Anchored rows U P x y) (k : Anchored rows W P a b)
    (one : LinearRows rows) (xa : x≠a) (xb : x≠b) (ya : y≠a) (yb : y≠b) : Disjoint U W := by
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨v,hv,vr,vt,s⟩ := h t ht
  obtain ⟨w,hw,wr,wt,l⟩ := k t hu
  have : v=w := by
    by_cases same : P=t.1
    · exact (s same).trans (l same).symm
    exact one same vr vt wr wt
  grind

theorem anchor_first (pq : P ≠ Q) (pt : P ≠ T) (px : x ∈ rows P) (py : y ∈ rows P)
    (qy : y ∈ rows Q) (tx : x ∈ rows T) (z : V) :
    Anchored rows (corners P Q T x y z) P x y := by
  intro t ht
  simp only [corners,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨x,Or.inl rfl,px,px,fun _ => rfl⟩
  · exact ⟨y,Or.inr rfl,py,py,fun _ => rfl⟩
  · exact ⟨y,Or.inr rfl,py,qy,fun h => (pq h).elim⟩
  · exact ⟨y,Or.inr rfl,py,qy,fun h => (pq h).elim⟩
  · exact ⟨x,Or.inl rfl,px,tx,fun h => (pt h).elim⟩
  · exact ⟨x,Or.inl rfl,px,tx,fun h => (pt h).elim⟩

theorem anchors (pq : P ≠ Q) (pt : P ≠ T) (qt : Q ≠ T)
    (xy : Before rows P x y) (yz : Before rows Q y z) (tz : z ∈ rows T) (tx : x ∈ rows T) :
    let S := corners P Q T x y z
    Anchored rows S P x y ∧ Anchored rows S Q y z ∧ Anchored rows S T z x := by
  dsimp only
  refine ⟨anchor_first pq pt xy.1 xy.2.1 yz.1 tx z,?_,?_⟩
  · rw [rotate,rotate T P Q]
    exact anchor_first qt pq.symm yz.1 yz.2.1 tz xy.2.1 x
  rw [rotate]
  exact anchor_first pt.symm qt.symm tz tx xy.1 yz.2.1 y

end OnlineReachabilityPreservers.IncidenceSample
