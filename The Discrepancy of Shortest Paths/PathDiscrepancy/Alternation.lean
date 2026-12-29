import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Vertex coloring in v4 §§5.2 and 7. A Bool selects one of the two signs. -/
namespace PathDiscrepancy
variable {V : Type*}

def sign (bit : Bool) : ℤ := if bit then 1 else -1

@[simp] theorem sign_flip (bit : Bool) : sign (!bit) = -sign bit := by
  cases bit <;> decide

def score (c : V → Bool) (p : List V) : ℤ := (p.map (sign ∘ c)).sum

def alternating (c : V → Bool) (p : List V) : Prop :=
  p.IsChain (fun x y => c x ≠ c y)

/-- Proposition 5.4 on any contiguous segment, including a singleton. -/
theorem alternatingHead (c : V → Bool) (v : V) (p : List V)
    (h : alternating c (v :: p)) :
    score c (v :: p) = if (v :: p).length % 2 = 0 then 0 else sign (c v) := by
  induction p generalizing v with
  | nil => simp [score]
  | cons w p ih =>
    obtain ⟨hne, htail⟩ := List.isChain_cons_cons.mp h
    have flip : sign (c w) = -sign (c v) := by
      change c v ≠ c w at hne
      cases hv : c v <;> cases hw : c w <;> simp_all [sign]
    change sign (c v) + score c (w :: p) = _
    rw [ih w htail, flip]
    simp only [List.length_cons]
    split_ifs <;> omega

theorem alternatingBound (c : V → Bool) (p : List V) (h : alternating c p) :
    |score c p| ≤ 1 ∧ (score c p = 0 ↔ p.length % 2 = 0) := by
  cases p with
  | nil => simp [score]
  | cons v p =>
    rw [alternatingHead c v p h]
    split <;> cases b : c v <;> simp_all [sign]

theorem score_neg (c : V → Bool) (p : List V) :
    score (fun v => !c v) p = -score c p := by
  induction p with
  | nil => simp [score]
  | cons v p ih =>
    change sign (!c v) + score (fun v => !c v) p = -(sign (c v) + score c p)
    rw [ih, sign_flip, neg_add]

/-- Equiprobability in Proposition 5.4, counting the two initial phases. -/
theorem symmetricPhase (c : V → Bool) (p : List V) :
    ([score c p, score (fun v => !c v) p].count (-1)) =
      [score c p, score (fun v => !c v) p].count 1 := by
  rw [score_neg]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

/-- Upper bound formulation of Definition 1.3 for simple vertex paths. -/
def discLE (paths : List V → Prop) (d : ℤ) : Prop :=
  ∃ c : V → Bool, ∀ p, paths p → |score c p| ≤ d

/-- Lemma 7.1, ordinary vertex upper bound, simultaneously on every walk. -/
theorem bipartiteVertex (adj : V → V → Prop) (side : V → Bool)
    (bip : ∀ u v, adj u v → side u ≠ side v) :
    discLE (fun p => p.IsChain adj) 1 := by
  refine ⟨side, fun p hp => (alternatingBound side p ?_).1⟩
  exact hp.imp (fun {u v} h => bip u v h)

/-- The matching lower bound when singleton paths are included. -/
theorem singletonLower (paths : List V → Prop) (v : V) (hv : paths [v])
    (d : ℤ) (h : discLE paths d) : 1 ≤ d := by
  obtain ⟨c, hc⟩ := h
  have b := hc [v] hv
  cases hcv : c v <;> simpa [score, sign, hcv] using b

end PathDiscrepancy
