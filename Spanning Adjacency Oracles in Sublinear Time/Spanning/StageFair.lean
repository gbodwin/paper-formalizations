import Spanning.StageDelta
import Spanning.RealWhp

namespace Spanning.Stage
open Scan Multi Color Random Shuffle Finset
variable {n l r j : ℕ} {I : Input n}

abbrev SeedAt (I : Input n) (l r j : ℕ) :=
  Random.Seed j (Nat.clog 2 n) (depth I l (2*r*j))

def readRanks (I : Input n) (lp : 0 < l) (r j : ℕ) (x : SeedAt I l r j) :=
  decodeRanks x (draw I lp (2*r*j))

def Obtained (I : Input n) (m : Mode) (lp : 0 < l) (r j : ℕ) (x : SeedAt I l r j) :=
  ∃ p ∈ domain I l, Pass I m l r j p ∧
    (readRanks I lp r j x).val = some (clip I l (2*r*j) p)

open Classical in
theorem finite_layer (hn : 1 < n) (I : Input n) (m : Mode) (lp : 0 < l) (le : l ≤ n) (r : ℕ) :
    let j := 100*Nat.clog 2 n
    n^94 * (univ.filter fun x => ¬Obtained I m lp r j x).card ≤ Fintype.card (SeedAt I l r j) := by
  intro j
  let f := failed I m l r j
  have pos : ∀ t, 0 ≤ f t := by
    intro t
    cases t with
    | none => exact zero_le_one
    | some _ => unfold f; rw [failed]; split <;> norm_num
  have b := draw_ok I lp le (2*r*j)
  apply Price.tail_of_indicator (Nat.pow_pos (Nat.zero_lt_of_lt hn))
    _ (fun x => f (Random.fixed x (draw I lp (2*r*j))))
  · intro x
    simp only [Obtained,readRanks,(rank_steps ..).1]
    cases Random.fixed x (draw I lp (2*r*j)) with
    | none => simp [f,failed]
    | some p => simp [f,failed]
  · rw [fixed_law j f rfl b]
    exact (Program.compare pos j b).trans ((add_le_add (ideal_bound hn I m lp r)
      le_rfl).trans (loss_bound hn I l (2*r*j)))

end Spanning.Stage
