import Spanning.RankLoop
import Spanning.RankCost
import Spanning.RowCost
import Spanning.ShuffleBatch

namespace Spanning.Shuffle
open Random Finset
variable {n w b : ℕ} {A X Y : Type}

theorem full_law (loss : Option A → ℚ) (D : Vertex n → Finset X) (T : Vertex n → X → Y)
    (source : Vertex n → (Y → Code A) → Code A) (finish : (Vertex n → Y) → Code A)
    (live : ∀ j, (D j).Nonempty)
    (law : ∀ j f, Program.ideal loss (source j f) =
      expectation (D j) (fun x => Program.ideal loss (f (T j x))))
    (a : Vertex n → Y) :
    Program.ideal loss (issue source finish (List.finRange n) a) =
      expectation (Fintype.piFinset D) (fun z => Program.ideal loss (finish (fun i => T i (z i)))) := by
  rw [issue_law loss D T source finish live law _ (List.nodup_finRange _)]
  have e (z : Vertex n → X) : fill T (List.finRange n) a z = fun i => T i (z i) := by
    funext i
    simp [fill,List.mem_finRange]
  simp only [e]

def rows (I : Input n) (k : ℕ) (f : (Vertex n → List ℕ) → Code A) :=
  issue (fun v => dice (I.degree v) k) f (List.finRange n) (fun _ => [])

theorem rows_ideal (loss : Option A → ℚ) (I : Input n) (k : ℕ)
    (f : (Vertex n → List ℕ) → Code A) :
    Program.ideal loss (rows I k f) =
      expectation (allTapes I) (fun z => Program.ideal loss (f (fun v => (z v).take k))) := by
  apply full_law loss (tapes I) (fun _ t => t.take k) _ f (fun v => rolls_live _)
  exact fun _ _ => dice_ideal .. 

theorem rows_budget (I : Input n) (k : ℕ) (large : n ≤ 2^w)
    (f : (Vertex n → List ℕ) → Code A) (done : ∀ a, Program.budget w (f a) b) :
    Program.budget w (rows I k f) (b+n*min k n) := by
  unfold rows
  rw [show b+n*min k n = b+(List.finRange n).length*min k n by simp]
  apply issue_bound _ f _ done
  intro v g u h
  have le : I.degree v ≤ n := by
    rw [← Scan.degree_match]
    change (nb I.graph v).card ≤ n
    simpa [Vertex] using card_le_univ (nb I.graph v)
  apply budget_mono (dice_cost g (le.trans large) (b := u) (k := k) (fun _ _ => h _))
  exact Nat.add_le_add_left (min_le_min_left _ le) _

end Spanning.Shuffle
