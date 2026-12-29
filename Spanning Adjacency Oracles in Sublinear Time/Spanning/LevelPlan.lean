import Spanning.LevelPair
import Spanning.LevelSurvival
import Spanning.Hyper

namespace Spanning.Levels
open Finset
variable {n k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Marks (n k : ℕ) := Fin k → Vertex n → Bool
abbrev Rows (n k : ℕ) := Fin (k+1) → Vertex n → Finset (Vertex n)
abbrev Tape (n k : ℕ) := Marks n k × Rows n k

def degreeRow (I : Input n) (v : Vertex n) := (I.neighbors v).toFinset

def blocks (I : Input n) (B : ℕ) (v : Vertex n) := (I.degree v-1)/B+1

def family (I : Input n) (B j : ℕ) (v : Vertex n) :=
  draw (degreeRow I v) (blocks I B v*j)

def readMarks (x : Marks n k) (t : ℕ) (v : Vertex n) :=
  if h : t < k then x ⟨t,h⟩ v else false

def readRows (I : Input n) (y : Rows n k) (t : ℕ) (v : Vertex n) :=
  if h : t < k+1 then (I.neighbors v).filter fun w => w ∈ y ⟨t,h⟩ v else []

def plan (I : Input n) (a : Tape n k) : Schedule I where
  rounds := k+1
  positive := Nat.succ_pos k
  selected := readMarks a.1
  sample := readRows I a.2
  valid t v w h := by
    rw [readRows] at h
    split at h
    · exact (List.mem_filter.mp h).1
    · contradiction

def markLaw (b : Bias K) (n k : ℕ) : Law K (Marks n k) :=
  (b.coins (Vertex n)).iid (Fin k)

def sampleLaw (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (I : Input n) (B j : ℕ) : Law K (Vertex n → Finset (Vertex n)) :=
  Law.independent (fun v => Law.uniform K (family I B j v) (draw_live ..))

def random (b : Bias K) (I : Input n) (k B j : ℕ) : Law K (Tape n k) :=
  (markLaw b n k).pair ((sampleLaw K I B j).iid (Fin (k+1)))

theorem sample_at (I : Input n) (a : Tape n k) (t : Fin (k+1)) (v w : Vertex n) :
    w ∈ (plan I a).sample t.val v ↔ w ∈ I.neighbors v ∧ w ∈ a.2 t v := by
  simp [plan,readRows,t.isLt]

end Spanning.Levels
