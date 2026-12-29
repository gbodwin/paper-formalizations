import Spanning.RankColor
import Spanning.LevelSample

namespace Spanning.Levels
open Shuffle Random Finset
variable {n w b : ℕ} {A : Type}

theorem row_slots (I : Input n) (k : Vertex n → ℕ) (wide : n ≤ 2^w)
    (f : (Vertex n → List ℕ) → Code A) (done : ∀ a, Program.budget w (f a) b)
    (xs : List (Vertex n)) (nd : xs.Nodup) (a : Vertex n → List ℕ) :
    Program.budget w (issue (fun v => dice (I.degree v) (k v)) f xs a)
      (b+∑ v ∈ xs.toFinset, min (k v) (I.degree v)) := by
  induction xs generalizing a with
  | nil => simpa [issue] using done a
  | cons v vs ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    rw [issue,List.toFinset_cons,sum_insert (by simpa using no),add_comm (min _ _),← add_assoc]
    have le : I.degree v ≤ n := by
      rw [← Scan.degree_match]
      change (nb I.graph v).card ≤ n
      simpa [Vertex] using card_le_univ (nb I.graph v)
    exact dice_cost _ (le.trans wide) (fun _ _ => ih d _)

abbrev Ranks (n : ℕ) := Vertex n → List ℕ
abbrev Slips (n k : ℕ) := Fin (k+1) → Ranks n
abbrev Grid (n k : ℕ) := Fin k → Vertex n → ℕ

def shorten (k : Vertex n → ℕ) (z : Ranks n) : Ranks n :=
  fun v => (z v).take (k v)

def deal (I : Input n) (k : Vertex n → ℕ) (f : Ranks n → Code A) :=
  issue (fun v => dice (I.degree v) (k v)) f (List.finRange n) (fun _ => [])

theorem deal_ideal (loss : Option A → ℚ) (I : Input n) (k : Vertex n → ℕ)
    (f : Ranks n → Code A) :
    Program.ideal loss (deal I k f) =
      expectation (allTapes I) (fun z => Program.ideal loss (f (shorten k z))) := by
  apply full_law loss (Shuffle.tapes I) (fun v t => t.take (k v)) _ f (fun _ => rolls_live _)
  exact fun _ _ => dice_ideal ..

theorem deal_depth (I : Input n) (k : Vertex n → ℕ) (wide : n ≤ 2^w) (f : Ranks n → Code A)
    (done : ∀ a, Program.budget w (f a) b) :
    Program.budget w (deal I k f) (b+∑ v, min (k v) (I.degree v)) := by
  have e := row_slots I k wide f done _ (List.nodup_finRange _) (fun _ => [])
  rwa [show (List.finRange n).toFinset = univ by ext; simp] at e

end Spanning.Levels
