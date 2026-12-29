import Spanning.Transcript
import Mathlib.Data.Nat.Log

/-! Audit specifications for Section 3, printed pp. 11–13.
These are targets, with no proof asserted or assumed. -/
namespace Spanning.Lower
open Finset
variable {n : ℕ}

/-- An entire seed fixes preprocessing and all future queries. The strong
version has a zero-probe query tree indexed by the promised pair. -/
abbrev Program (n p q : ℕ) :=
  Tree n (Vertex n → Vertex n → Tree n Bool q) p

structure Scheme (n p q : ℕ) where
  Seed : Type
  coins : Finset Seed
  live : coins.Nonempty
  program : Seed → Program n p q

variable {p q : ℕ}

def respond (I : Input n) (T : Program n p q) (x y : Vertex n) : Bool :=
  (((T.run I).1 x y).run I).1

def Correct (I : Input n) (T : Program n p q) (budget : ℕ) (strong : Bool) :=
  ∃ H, Spans I.graph H ∧ H.card ≤ budget ∧
    ∀ x y, (strong = true → key x y ∈ I.graph) →
      (respond I T x y = true ↔ key x y ∈ H)

open Classical in
noncomputable def wins (s : Scheme n p q) (I : Input n) (budget : ℕ) (strong : Bool) :=
  s.coins.filter fun seed => Correct I (s.program seed) budget strong

/-- Pointwise success at least 2/3 on every input list realization. -/
def WeakFamily (p q : ℕ → ℕ) :=
  ∃ C d N : ℕ, ∀ n ≥ N, q n ≤ C*(1+Nat.clog 2 n)^d ∧
    ∃ s : Scheme n (p n) (q n), ∀ I : Input n,
      2*s.coins.card ≤ 3*(wins s I (C*n) false).card

def StrongFamily (p size : ℕ → ℕ) :=
  ∃ C N : ℕ, 0 < C ∧ ∀ n ≥ N,
    ∃ s : Scheme n (p n) 0, ∀ I : Input n,
      s.coins.card ≤ C*(wins s I (size n) true).card

def Subquadratic (size : ℕ → ℕ) :=
  ∀ k : ℕ, ∃ N, ∀ n ≥ N, k*size n ≤ n^2

/-- The reciprocal-exponent formulation uses every fixed positive integer
r. Its numerical right hand side represents the rth power of the probe
lower bound for δ=1/r, allowing a constant factor. -/
def Target31 : Prop :=
  ∀ p q : ℕ → ℕ, WeakFamily p q →
    ∀ r : ℕ, 0 < r → ∃ C N : ℕ, ∀ n ≥ N, n^(r-1) ≤ C*(p n)^r

def Target32 : Prop :=
  ∀ p size : ℕ → ℕ, StrongFamily p size → Subquadratic size →
    ∃ C N : ℕ, ∀ n ≥ N, n ≤ C*p n

theorem query_zero (I J : Input n) (T : Tree n Bool 0) : T.run I = T.run J := by
  cases T
  rfl

theorem strong_fixed {I J : Input n} (T : Program n p 0)
    (same : ∀ entry ∈ T.trace I, J.reply entry.1 = entry.2) (x y : Vertex n) :
    respond J T x y = respond I T x y := by
  rw [respond,respond,(T.agree same).2,query_zero J I]

end Spanning.Lower
