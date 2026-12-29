import PivotMeter
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity
open Algorithmic Learn Algorithmic.Quad
/-- Only the sign of a failed test matters. No order or tie-breaking
assumption appears in the regret argument. -/
structure Rule (V : Type) [Fintype V] where
  pick : Mat V → (V → ℝ) → Option (X V)
  sound : ∀ M u, match pick M u with
    | some v => (form M u).q v < 0
    | none => ∀ v, 0 ≤ (form M u).q v
namespace Rule
variable {V : Type} [Fintype V] (rule : Rule V)
def check (M : Mat V) (P j : ℝ) (p : V → ℝ) := rule.pick M (scaled P j p)
variable (M : Mat V)
def pay (P : ℝ) (j : ℕ) (p : V → ℝ) (i : V) : ℝ :=
  match check rule M P j p with
  | none => 0
  | some v => ⌊bound V j * Quad.dist v i⌋₊
def history (P : ℝ) (j t : ℕ) := play (run (pay rule M P j) t)
def good (P : ℝ) (j : ℕ) := (range (Quad.rounds V j)).filter fun t =>
  check rule M P j (history rule M P j t) = none
def choose (P : ℝ) (j : ℕ) : V → ℝ :=
  if P = 0 then unif V else
  if h : (good rule M P j).Nonempty then blend j (history rule M P j ((good rule M P j).min' h))
  else unif V
theorem choose_prob [Nonempty V] (P : ℝ) (j : ℕ) : Prob (choose rule M P j) := by
  unfold choose
  split
  · exact unif_prob
  split
  · exact blend_prob j (play_prob (run_nn _ _))
  · exact unif_prob

def certificate (Q : Mat V → Cut V) (κ : ℕ) (A : Mat V) :=
  choose rule A |rect A (Q A)| (8*κ)

def decompose (Q : Mat V → Cut V) (κ : ℕ) (A : Mat V) (τ : ℝ) :=
  search A τ Q (certificate rule Q κ)

end Rule
end GraphRegularity
