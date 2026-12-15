import OnlineReachabilityPreservers.HalfCrossingQuiet
import OnlineReachabilityPreservers.HalfSixTriangleCover
import OnlineReachabilityPreservers.TurnSix

/-! Choose a middle vertex on each directed triangle. Only the six endpoint incidences are reserved. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

structure Corner (rows : Fin p → List (Fin n)) where
  x : Fin n
  y : Fin n
  z : Fin n
  i : Fin p
  j : Fin p
  k : Fin p
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  xy : Before rows i x y
  yz : Before rows j y z
  zx : Before rows k z x

def marks (t : Corner rows) : Finset (Fin p × Fin n) :=
  {(t.i,t.x),(t.i,t.y),(t.j,t.y),(t.j,t.z),(t.k,t.z),(t.k,t.x)}

theorem six (t : Corner rows) : (marks t).card ≤ 6 := by
  unfold marks
  iterate 5 refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  simp

def Packed {L : Type} (f : L → Corner rows) : Prop :=
  ∀ a b, a ≠ b → Disjoint (marks (f a)) (marks (f b))

theorem Packed.eq {L : Type} {f : L → Corner rows} (h : Packed f)
    {a b : L} {v : Fin p × Fin n} (l : v ∈ marks (f a)) (r : v ∈ marks (f b)) : a = b :=
  by_contra fun e => disjoint_left.mp (h a b e) l r

theorem same_row (one : Unique rows) {i j : Fin p} {x y : Fin n}
    (xy : Before rows i x y) (u : x ∈ rows j) (v : y ∈ rows j) : i = j :=
  by_contra fun e => listBefore_ne xy (one e xy.1 u xy.2.1 v)

end OnlineReachabilityPreservers.Yew
