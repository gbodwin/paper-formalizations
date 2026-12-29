import Directed.HeightState
namespace Directed.Height
open Finset Adaptive Maker Fair
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]

def request (U : Finset V) (B : ℚ) (w : Family V) (j : Pair V) : ℕ × ℕ :=
  let R := Rational.essential (active G U j.1 j.2)
  let s := index R U B (w j)
  (s, volume (V ⊕ ↥R) V s)

/-- Counts grid vectors once per grid and remaining demand, including the general
LP even when a shortcut could answer it. Intended only for mathematical accounting. -/
def charge (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ) :=
  ∑ j ∈ P, (request G U B w j).2

def perStep (n : ℕ) (L : ℚ) := n^2 * pool n L

variable {L B : ℚ} {r : ℕ} {w : Family V}

theorem charge_bound (h : Ready L (r+1) B w) (P : Finset (Pair V)) (U : Finset V) :
    charge G P U w B ≤ perStep (Fintype.card V) L := by
  let M := pool (Fintype.card V) L
  calc
    _ ≤ ∑ _j ∈ P, M := sum_le_sum fun j _ =>
      (graph_bound (Rational.essential (active G U j.1 j.2)) U (w j) h.bound).2
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_bound P)

def Plan (cmp : ℚ → ℚ → Bool) (L : ℚ) :
    ℕ → Finset (Pair V) → Finset V → Family V → ℚ → Prop
  | 0,_,_,w,B => Ready L 0 B w
  | r+1,P,U,w,B =>
    let e := update G cmp P U w B
    let n := Fintype.card V
    let a := weight P U w
    let b := weight P U (Maker.next G U B w)
    Ready L (r+1) B w ∧
    (∀ j, (request G U B w j).1 ≤ cutoff n L) ∧ charge G P U w B ≤ perStep n L ∧
    b.num.natAbs*a.den ≤ comparisonLimit n L ∧ a.num.natAbs*b.den ≤ comparisonLimit n L ∧
    ∀ j : ↥P, ∀ Y : Finset V, Plan cmp L r (P.erase j.val) (U \ Y) e.1 e.2

theorem plan (cmp : ℚ → ℚ → Bool) (h : Ready L r B w) (P : Finset (Pair V)) (U : Finset V) :
    Plan G cmp L r P U w B := by
  induction r generalizing B w P U with
  | zero => exact h
  | succ r ih =>
    have c := compare_size h G P U
    rw [Plan]
    exact ⟨h,fun j => (graph_bound (Rational.essential (active G U j.1 j.2)) U (w j) h.bound).1,
      charge_bound G h P U,c.1,c.2,fun _ _ => ih (h.step G cmp P U) _ _⟩

theorem preparation (L : ℚ) :
    let P := initial G L
    Plan G (logarithmic (Fintype.card V)) L P.card P univ (fun _ _ => 1/L) (1/L) :=
  plan G _ (begin_ready (initial G L) L) _ _
end Directed.Height
