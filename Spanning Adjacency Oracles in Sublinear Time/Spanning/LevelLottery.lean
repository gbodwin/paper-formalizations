import Spanning.LevelIssue

namespace Spanning.Levels
open Shuffle Random Finset
variable {n k M w b : ℕ} {A : Type}

def inputGrid (n k M : ℕ) :=
  Fintype.piFinset fun _ : Fin k => Color.words (Vertex n) (range M)

def inputRanks (I : Input n) (k : ℕ) :=
  Fintype.piFinset fun _ : Fin (k+1) => allTapes I

def tossGrid (n k : ℕ) (pos : 0 < M) (f : Grid n k → Code A) :=
  issue (fun _ => color n pos) f (List.finRange k) (fun _ _ => 0)

def tossRanks (I : Input n) (k : ℕ) (m : Vertex n → ℕ) (f : Slips n k → Code A) :=
  issue (fun _ => deal I m) f (List.finRange (k+1)) (fun _ _ => [])

theorem grid_ideal (loss : Option A → ℚ) (n k : ℕ) (pos : 0 < M) (f : Grid n k → Code A) :
    Program.ideal loss (tossGrid n k pos f) =
      expectation (inputGrid n k M) (fun z => Program.ideal loss (f z)) := by
  refine full_law loss (fun _ => Color.words (Vertex n) (range M)) (fun _ x => x) _ f ?_ ?_ _
  · exact fun _ => Fintype.piFinset_nonempty.mpr (fun _ => ⟨0,mem_range.mpr pos⟩)
  · exact fun _ _ => color_law ..

theorem ranks_ideal (loss : Option A → ℚ) (I : Input n) (k : ℕ) (m : Vertex n → ℕ)
    (f : Slips n k → Code A) :
    Program.ideal loss (tossRanks I k m f) =
      expectation (inputRanks I k) (fun z => Program.ideal loss (f (fun i => shorten m (z i)))) := by
  apply full_law loss (fun _ => allTapes I) (fun _ => shorten m) _ f (fun _ => batch_live I)
  exact fun _ _ => deal_ideal ..

abbrev InputData (n k : ℕ) := Grid n k × Slips n k

def dealAll (I : Input n) (k : ℕ) (pos : 0 < M) (m : Vertex n → ℕ) : Code (InputData n k) :=
  tossGrid n k pos fun z => tossRanks I k m fun a => .stop (some (z,a))

def allocated (I : Input n) (k : ℕ) (m : Vertex n → ℕ) :=
  (k+1)*(∑ v, min (m v) (I.degree v)) + k*n

theorem dealAll_depth (I : Input n) (k : ℕ) (pos : 0 < M) (m : Vertex n → ℕ)
    (wide : n ≤ 2^w) (fit : M ≤ 2^w) :
    Program.budget w (dealAll I k pos m) (allocated I k m) := by
  unfold allocated dealAll tossGrid
  rw [show k*n = (List.finRange k).length*n by simp]
  refine issue_bound _ _ (fun _ f _ h => color_budget pos fit f h) ?_ _ _
  intro z
  unfold tossRanks
  rw [show (k+1)*(∑ v, min (m v) (I.degree v)) =
    0+(List.finRange (k+1)).length*(∑ v, min (m v) (I.degree v)) by simp]
  refine issue_bound (fun _ => deal I m) (fun a => .stop (some (z,a))) (b := 0)
    (fun _ f _ h => deal_depth I m wide f h) (fun _ => trivial) (List.finRange (k+1)) (fun _ _ => [])

end Spanning.Levels
