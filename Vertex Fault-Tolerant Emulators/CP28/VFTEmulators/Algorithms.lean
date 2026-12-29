import VFTEmulators.Greedy

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

open scoped Classical in
def links (P : V → V → Prop) : Graph V :=
  (univ.filter fun p : V × V => p.1 ≠ p.2 ∧ P p.1 p.2).image fun p => s(p.1,p.2)

/-- A coin indexed by the currently processed edge and the ordered pair of neighbors.
For independent uniform coordinates, exactly one out of d² outcomes is accepted. -/
def pairs (d : ℕ) (coins : Sym2 V → V → V → Fin (d^2)) : Bonus V :=
  fun history x y F => links fun u v =>
    u ∉ F ∧ v ∉ F ∧ Adj history.toFinset x u ∧ Adj history.toFinset y v ∧
    (coins s(x,y) u v).val = 0

def algorithm1 (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f d : ℕ)
    (coins : Sym2 V → V → V → Fin (d^2)) :=
  greedy G W f 5 (pairs d coins)

theorem lemma_2_2 (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f d : ℕ)
    (coins : Sym2 V → V → V → Fin (d^2)) :
    Emulator G (algorithm1 G W f d coins) (undirected W) f 5 :=
  greedy_stretch G W f (by decide) _

def chainEdges (p : List V) := List.zipWith Sym2.mk p p.tail

def bucket (b : ℕ) (history : List (Sym2 V)) (x : V) (e : Sym2 V) :=
  (history.filter fun a => decide (x ∈ a)).idxOf e / b

def localAt (b : ℕ) (history : List (Sym2 V)) (p : List V) : Prop :=
  ∀ (l r : List V) (x y z : V), p = l ++ x :: y :: z :: r →
    bucket b history y s(x,y) = bucket b history y s(y,z)

def completed (b k : ℕ) (history : List (Sym2 V)) (e : Sym2 V)
    (p : List V) (u v : V) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.length ≤ k+1 ∧ e ∈ chainEdges p ∧
  p.IsChain (Adj history.toFinset) ∧ localAt b history p

/-- Coordinate range d^(j-1) for a j-edge vertex sequence. Ordered walks may
repeat nodes, whereas SALAD paths in the counting argument must be simple. -/
abbrev PathCoins (V : Type*) (d : ℕ) :=
  Sym2 V → (p : List V) → Fin (d^(p.length - 2))

def paths (b k d : ℕ) (coins : PathCoins V d) : Bonus V :=
  fun history x y _ => links fun u v =>
    ∃ p, completed b k history s(x,y) p u v ∧ (coins s(x,y) p).val = 0

def algorithm2 (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f k b d : ℕ)
    (coins : PathCoins V d) :=
  greedy G W f (2*k-1) (paths b k d coins)

theorem lemma_3_1 (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f k b d : ℕ)
    (hk : 0 < k) (coins : PathCoins V d) :
    Emulator G (algorithm2 G W f k b d coins) (undirected W) f (2*k-1) :=
  greedy_stretch G W f (by omega) _

end
end VFTEmulators
