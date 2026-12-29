import Spanning.LevelMassPair
import Spanning.LevelMarkGrid
import Spanning.LevelRankLaw

namespace Spanning.Levels
open Finset Shuffle
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n k M : ℕ}

def gridRead (p : ℕ) (z : Grid n k) : Option (Marks n k) :=
  chooseAll fun i => chooseAll fun v => markBit p (z i v)

def rankRead (I : Input n) (m : Vertex n → ℕ) (a : Slips n k) : Rows n k :=
  fun i v => (sample I v (m v) (a i v)).out.toFinset

def unpack (I : Input n) (p : ℕ) (m : Vertex n → ℕ) (x : InputData n k) : Option (Tape n k) :=
  both (gridRead p x.1) (some (rankRead I m x.2))

theorem bit_transport [FloorSemiring K] (b : Bias K) (n k M : ℕ) :
    Dominated (inputGrid n k M) (gridRead ⌊(M:K)*b.p⌋₊) (markLaw b n k) := by
  let p := ⌊(M:K)*b.p⌋₊
  have e : Dominated (Color.words (Vertex n) (range M))
      (fun a => chooseAll fun v => markBit p (a v)) (b.coins (Vertex n)) :=
    dom_pi (J := Vertex n) (E := fun _ => range M) (f := fun _ => markBit p)
      (μ := fun _ => b.flip) (fun _ => mark_dom b M)
  exact dom_pi (J := Fin k) (E := fun _ => Color.words (Vertex n) (range M))
    (f := fun _ a => chooseAll fun v => markBit p (a v))
    (μ := fun _ => b.coins (Vertex n)) (fun _ => e)

theorem dom_rows {J A B : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    {E : J → Finset A} {f : J → A → B} {μ : J → Law K B}
    (h : ∀ j, Dominated (E j) (fun x => some (f j x)) (μ j)) :
    Dominated (Fintype.piFinset E) (fun x => some fun j => f j (x j)) (Law.independent μ) := by
  have z := dom_pi (f := fun j x => some (f j x)) h
  have eq (x : J → A) : chooseAll (fun j => some (f j (x j))) = some fun j => f j (x j) :=
    (chooseAll_iff ..).mpr (fun _ => rfl)
  simp only [eq] at z
  exact z

theorem rank_transport [FloorSemiring K] (I : Input n) (ρ : K) (k j : ℕ) :
    Dominated (inputRanks I k) (fun a => some (rankRead I (amount I ρ j) a))
      ((Law.independent (rowLaw I ρ j)).iid (Fin (k+1))) := by
  let f := fun v t => (sample I v (amount I ρ j v) t).out.toFinset
  have e (v) : Dominated (Shuffle.tapes I v) (fun x => some (f v x)) (rowLaw I ρ j v) := by
    have h := balanced I (amount I ρ j v) v
    rw [Scan.rows_match] at h
    exact uniform_dom h (draw_live ..)
  have d := dom_rows (J := Vertex n) (f := f) (E := Shuffle.tapes I) (μ := rowLaw I ρ j) e
  exact dom_rows (J := Fin (k+1)) (E := fun _ => allTapes I)
    (f := fun _ a v => f v (a v)) (μ := fun _ => Law.independent (rowLaw I ρ j)) (fun _ => d)

theorem ticket_dom [FloorSemiring K] (b : Bias K) (I : Input n) (k M j : ℕ) (ρ : K) :
    Dominated (tickets I k M) (unpack I ⌊(M:K)*b.p⌋₊ (amount I ρ j)) (paper b I k ρ j) :=
  dom_pair (bit_transport b n k M) (rank_transport I ρ k j)

end Spanning.Levels
