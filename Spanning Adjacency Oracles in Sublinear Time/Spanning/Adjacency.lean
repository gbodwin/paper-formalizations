import Spanning.InitialUpper

namespace Spanning.Adjacency
open Memory.CPU
variable {n c k : ℕ} {D : Type}

/-- Definition 1.1. The only input supplied to an ordinary query
besides the two IDs and the stored data is a read-only adjacency bit
interface. The promised variant receives no input interface. -/
structure Reader (n : ℕ) (D : Type) where
  ordinary : D → Decoder n → Vertex n → Vertex n → Memory.CPU.Task Bool
  promised : D → Vertex n → Vertex n → Memory.CPU.Task Bool

def time (n c k : ℕ) := c*(Nat.clog 2 n + 1)^k

def Fast (q : Reader n D) (d : D) (c k : ℕ) :=
  ∀ u v, (q.promised d u v).steps ≤ time n c k ∧
    ∀ adj, (q.ordinary d adj u v).steps ≤ time n c k

def Answers (q : Reader n D) (d : D) (I : Input n) (G : Graph (Vertex n)) :=
  (∀ u v, (q.ordinary d I.adj u v).val = true ↔ key u v ∈ G) ∧
  ∀ u v, key u v ∈ I.graph → ((q.promised d u v).val = true ↔ key u v ∈ G)

def Polylog {Store : ℕ → Type} (q : ∀ n, Reader n (Store n)) (valid : ∀ n, Store n → Prop) :=
  ∃ c k, ∀ n d, valid n d → Fast (q n) d c k

/-- A transcript has arbitrary order, repetitions and length. -/
theorem history (q : Reader n D) (d : D) (I : Input n) (G : Graph (Vertex n))
    (ok : Answers q d I G) (xs : List (Edge n)) :
    xs.map (fun e => (q.ordinary d I.adj e.1 e.2).val) =
      xs.map (fun e => decide (key e.1 e.2 ∈ G)) := by
  apply List.map_congr_left
  intro e _
  exact Bool.eq_iff_iff.mpr ((ok.1 e.1 e.2).trans (by simp))

theorem promised_history (q : Reader n D) (d : D) (I : Input n) (G : Graph (Vertex n))
    (ok : Answers q d I G) (xs : List (Edge n)) (legal : ∀ e ∈ xs, key e.1 e.2 ∈ I.graph) :
    xs.map (fun e => (q.promised d e.1 e.2).val) =
      xs.map (fun e => decide (key e.1 e.2 ∈ G)) := by
  apply List.map_congr_left
  intro e he
  exact Bool.eq_iff_iff.mpr ((ok.2 e.1 e.2 (legal e he)).trans (by simp))

def withMatrix (read : D → Vertex n → Vertex n → Memory.CPU.Task Bool) : Reader n D where
  promised := read
  ordinary d adj u v :=
    let q := read d u v
    ⟨adj u v && q.val,q.steps+2⟩

end Spanning.Adjacency
