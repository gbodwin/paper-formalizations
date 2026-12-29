import PartialEFT.Run

namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] [LinearOrder V] [Fintype V]
  {G : Graph V E} {s t : V} {D : Finset E} {r i f : ℕ}

/-- Predicate tests in the two nested scans defining choices, evaluated
for each vertex at each layer. One row test and one test per edge per row. -/
def layers (G : Graph V E) (D : Finset E) (t : V) (r : ℕ) :=
  ∑ i ∈ range (min r (Fintype.card V)),
    (univ.sort (α := V) (· ≤ ·)).length *
    ((G.table D t i).length * (1 + (D.sort (· ≤ ·)).length))

def layerBound (n m : ℕ) := n * (n * (n * (1+m)))

theorem layers_le (G : Graph V E) (D : Finset E) (t : V) (r : ℕ) :
    G.layers D t r ≤ layerBound (Fintype.card V) D.card := by
  unfold layers layerBound
  simp only [length_sort,card_univ]
  apply le_trans (sum_le_card_nsmul _ _ _ (fun i _ =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (G.table_rows D t i))))
  rw [smul_eq_mul,card_range]
  exact Nat.mul_le_mul_right _ (min_le_right _ _)

/-- Accumulate the layer counts on the very residual sets reached by decideCut. -/
def inner (G : Graph V E) (e : E) (r : ℕ) (D : Finset E) (f : ℕ) : ℕ :=
  G.layers D (G.right e) r +
  match G.search D (G.left e) (G.right e) r with
  | none => 0
  | some path => match f with
    | 0 => 0
    | g+1 => G.inner e r (D \ path.toFinset) g

theorem inner_le (G : Graph V E) (e : E) (r : ℕ) (D : Finset E) (f m : ℕ)
    (h : D.card ≤ m) :
    G.inner e r D f ≤ (G.decideCut e r D f).2 * layerBound (Fintype.card V) m := by
  induction f generalizing D with
  | zero =>
    have l := (G.layers_le D (G.right e) r).trans (show
        layerBound (Fintype.card V) D.card ≤ layerBound (Fintype.card V) m by
      unfold layerBound; gcongr)
    rw [inner,decideCut]
    cases G.search D (G.left e) (G.right e) r <;> simpa using l
  | succ f ih =>
    have l := (G.layers_le D (G.right e) r).trans (show
        layerBound (Fintype.card V) D.card ≤ layerBound (Fintype.card V) m by
      unfold layerBound; gcongr)
    rw [inner,decideCut]
    cases G.search D (G.left e) (G.right e) r
    · simpa using l
    · rename_i p
      simp only [Nat.succ_mul]
      rw [add_comm]
      exact Nat.add_le_add (ih (D \ p.toFinset) ((card_le_card sdiff_subset).trans h)) l

def outer (G : Graph V E) (r f : ℕ) : List E → ℕ
  | [] => 0
  | e :: p =>
    G.outer r f p + G.inner e r (G.timedScan r f p).1 f

theorem outer_le (G : Graph V E) (r f : ℕ) (p : List E) (m : ℕ) (le : p.length ≤ m) :
    G.outer r f p ≤ (G.timedScan r f p).2 * layerBound (Fintype.card V) m := by
  induction p with
  | nil => simp [outer]
  | cons e p ih =>
    have small : p.length ≤ m := by simp at le; omega
    simp only [outer,timedScan,add_mul]
    exact Nat.add_le_add (ih small) (G.inner_le e r _ f m ((G.outer_calls r f p).1.trans small))

def visits (G : Graph V E) (r f : ℕ) (D : Finset E) :=
  G.outer r f (D.sort (· ≤ ·)).reverse

theorem polynomial (G : Graph V E) (r f : ℕ) (D : Finset E) :
    G.visits r f D ≤ D.card^2 * layerBound (Fintype.card V) D.card := by
  unfold visits
  apply (G.outer_le r f _ D.card (by simp)).trans
  exact Nat.mul_le_mul_right _ (by simpa using
    (G.outer_calls r f (D.sort (· ≤ ·)).reverse).2)

end PartialEFT.Graph
