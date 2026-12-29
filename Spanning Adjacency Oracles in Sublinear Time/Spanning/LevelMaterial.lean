import Spanning.LevelStreams
import Spanning.LevelStore

namespace Spanning.Levels
open Finset PairSet
variable {n : ℕ} {I : Input n} (p : Schedule I)

structure Matches (q : Index n) : Prop where
  limits : q.limit = stop p
  history : ∀ t ≤ p.rounds, q.row t = start p t
  edges : Encodes q.edges (saved p)
  witnesses : Encodes q.witnesses (pairs p)

/-- The sampled lists and mark bits are input to this deterministic
part of preprocessing. The two streams are produced by additional
scans of those same lists. The argument u denotes scratch contents on
entry to each row. The proof allows arbitrary stale identifiers. -/
noncomputable def material (u : Requests n) : Memory.CPU.Task (Index n) :=
  let a := trace p p.rounds
  let h := a.val
  let e := store (edgeLog p h u)
  let b := store (pairLog p h u)
  ⟨⟨h.limit,h.rows,e.val,b.val⟩,
    a.steps+104*(p.rounds*n+reads p p.rounds)+e.steps+b.steps+15⟩

theorem material_ok (u : Requests n) : Matches p (material p u).val := by
  have x := (store_ok (edgeLog p (trace p p.rounds).val u)).1
  have y := (store_ok (pairLog p (trace p p.rounds).val u)).1
  rw [edges_exact] at x
  rw [pairs_exact] at y
  exact ⟨funext fun v => trace_limit p _ v (stop_lt p v),trace_rows p _,x,y⟩

def buildLimit (n k b : ℕ) :=
  8*n+4+k*(48*n+9)+16*b+104*(k*n+b)+
    ((k*n+b)*(25*height n+33)+4)+(b*(25*height n+33)+4)+15

theorem material_steps (u : Requests n) :
    (material p u).steps ≤ buildLimit n p.rounds (reads p p.rounds) := by
  let h := (trace p p.rounds).val
  obtain ⟨a,b⟩ := lengths p u h
  have e := (store_ok (edgeLog p h u)).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _)
  have d := (store_ok (pairLog p h u)).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _)
  simp only [material,trace_steps,buildLimit]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left e _) d) _

end Spanning.Levels
