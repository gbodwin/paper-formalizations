import OnlineReachabilityPreservers.ZoneHaloReduce

/-! The separation criterion at half cutoff seven permits interleaved pieces. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.SevenRanks
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

variable {J : Type} [LinearOrder J] {out : J → List (Fin n)} {parent : J → Fin p}

def Avoid (rows : Fin p → List (Fin n)) (out : J → List (Fin n))
    (parent : J → Fin p) (F : Test n p) :=
  ∀ ⦃i j : J⦄, i ≠ j → parent i = parent j →
    ∀ ⦃x y z : Fin n⦄, x ∈ out i → y ∈ out i → z ∈ out j →
      score rows F (parent i) x ≤ (rows (parent i)).idxOf z →
      (rows (parent i)).idxOf z ≤ score rows F (parent i) y → False

theorem Core.split (h : Core rows kept) (mono : Monotone parent)
    (steps : ∀ ⦃i x y⦄, Before out i x y → Before kept (parent i) x y)
    (disj : ∀ ⦃i j x⦄, i ≠ j → parent i = parent j → x ∈ out i → x ∈ out j → False)
    (a : Avoid rows out parent (Arc rows)) (b : Avoid rows out parent (Early rows)) :
    HalfBridgeFree (Before out) 7 := by
  intro d small bridge early
  let v (z : ℕ) := bridge.vertex ⟨min z (d+1),by omega⟩
  let piece (z : ℕ) := bridge.arc ⟨min z d,by omega⟩
  have atV (j : Fin (d+2)) : v j.val = bridge.vertex j := by
    have bound : j.val ≤ d+1 := by omega
    simp [v,Nat.min_eq_left bound,Fin.eta]
  have useStep (j : ℕ) (hj : j < d+1) : Before out (piece j) (v j) (v (j+1)) := by
    let q : Fin (d+1) := ⟨j,hj⟩
    have id : piece j = bridge.arc q := by simp [piece,q,Nat.min_eq_left (show j ≤ d by omega)]
    rw [id,show v j = bridge.vertex q.castSucc from atV q.castSucc,
      show v (j+1) = bridge.vertex q.succ from atV q.succ]
    exact bridge.arcStep q
  have river : Before out bridge.river (v 0) (v (d+1)) := by
    rw [show v 0 = bridge.vertex 0 from atV 0,
      show v (d+1) = bridge.vertex (Fin.last (d+1)) from atV (Fin.last (d+1))]
    exact bridge.riverStep
  have ne (i j : ℕ) (lt : i < j) (hi : j < d+1) : piece i ≠ piece j := by
    intro e
    have val := congrArg Fin.val (bridge.distinctArcs e)
    simp at val
    omega
  apply Trace.impossible (rows := rows) (kept := kept)
  refine ⟨h,d+1,by omega,v,fun i => parent (piece i),parent bridge.river,?_,
    fun i hi => steps (useStep i hi),steps river,?_,?_,?_,?_,?_⟩
  · intro i j hi hj eq
    have val := congrArg Fin.val (bridge.distinctVertices eq)
    simp at val
    omega
  · intro i last
    have id : piece i = bridge.arc (Fin.last d) := by
      have : i = d := by omega
      simp [piece,this,Fin.last]
    apply lt_of_le_of_ne (mono (show piece i ≤ bridge.river by rw [id]; exact early.le))
    exact fun e => disj (bridge.river_ne_arc _).symm e (useStep i (by omega)).2.1
      (by rw [last]; exact river.2.1)
  · intro i hi eq
    exact disj (ne i (i+1) (by omega) hi) eq (useStep i (by omega)).2.1 (useStep _ hi).1
  · exact fun eq => disj (bridge.river_ne_arc _).symm eq (useStep 0 (by omega)).1 river.1
  · intro i j lt hi eq
    exact a (ne i j lt hi) eq (useStep i (by omega)).2.1 (useStep i (by omega)).1 (useStep j hi).1
  intro i hi eq
  have u := b (i := piece i) (j := bridge.river) (bridge.river_ne_arc _).symm eq
    (useStep i hi).1 (useStep i hi).2.1 river.2.1
  rw [eq] at u
  exact u

end OnlineReachabilityPreservers.SevenRanks
