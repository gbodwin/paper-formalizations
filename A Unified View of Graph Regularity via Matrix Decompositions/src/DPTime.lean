import LoopSchemes
noncomputable section
open scoped Classical
open Finset

/- A costed evaluation of Fast.run and Loops.solve after the ordered search.
The model charges one slot for setup, candidate processing or comparison.
For k generated candidates (k+2)^2 allows a quadratic duplicate/key scan
plus three objective scans. The input cost of each slot and the search cost
are explicit parameters. The model does not count reduction steps of Lean. -/
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast GraphRegularity.Dynamic
variable {V : Type} [Fintype V]

def charge (k : ℕ) := (k+2)^2

theorem scan_room (k : ℕ) : 1 + k + k*k + 3*(k+1) = charge k := by
  unfold charge
  ring

theorem charge_mono {k m : ℕ} (h : k ≤ m) : charge k ≤ charge m :=
  Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 2

abbrev Batch (V : Type) := Finset (Finset V) × ℕ
abbrev Result (V : Type) := Ratio.Solver V × ℕ

variable [Nonempty V]

/-- Evaluate each child once. Count candidate pairs before taking the image by union. -/
def build (D : Output V) : Dynamic.Tree V → Batch V
  | .leaf v => ({∅,{v}}, charge 0)
  | .fork l r =>
    let x := build D l
    let y := build D r
    let d := resolution D.len (height (tree V))
    let u := shrink (g D.e D.mask) d (nodes l ∪ nodes r) (join x.1 y.1)
    (u,x.2 + y.2 + charge (x.1.card * y.1.card))

theorem table_eq (D : Output V) (t : Dynamic.Tree V) :
    (build D t).1 = table D t := by
  induction t with
  | leaf v => rfl
  | fork l r ih jh =>
    rw [build]
    dsimp only
    rw [ih,jh]
    rfl

/-- One extra charge in the induction invariant reserves the root scan. -/
theorem all_joins (D : Output V) (b : ℕ)
    (cap : ∀ l r, (table D l).card * (table D r).card ≤ b)
    (t : Dynamic.Tree V) (ht : Valid t) :
    (build D t).2 + charge b ≤ 2*(nodes t).card*charge b := by
  induction t with
  | leaf v =>
    simp only [build,nodes,card_singleton,mul_one,two_mul]
    exact Nat.add_le_add_right (charge_mono (Nat.zero_le b)) _
  | fork l r ih jh =>
    obtain ⟨vl,vr,dis⟩ := ht
    rw [build,nodes,card_union_of_disjoint dis,mul_add,add_mul]
    dsimp only
    rw [table_eq,table_eq]
    have hc := charge_mono (cap l r)
    have hl := ih vl
    have hr := jh vr
    omega

def finish (A : Mat V) (u : Batch V) : Result V :=
  (bestSide A u.1, u.2 + charge u.1.card)

def evaluate (A : Mat V) (result : Option (Output V)) : Result V :=
  match result with
  | some D => finish A (build D (tree V))
  | none => finish A (univ,0)

theorem evaluate_eq (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ) :
    (evaluate A (initial A τ Q κ)).1 = Fast.run A τ Q κ := by
  unfold Fast.run
  cases initial A τ Q κ with
  | none => rfl
  | some D => simp only [evaluate,finish,table_eq]

def ceiling (n c q : ℕ) :=
  2^(4*Fast.exponent c q) + (2*(n+1)^2)^4

theorem evaluate_bound {c q : ℕ} (A : Mat V) (r : Option (Output V))
    (h : Cap r c q) :
    (evaluate A r).2 ≤ 2*Fintype.card V*charge (ceiling (Fintype.card V) c q) := by
  let b := ceiling (Fintype.card V) c q
  cases r with
  | none =>
    have sub : (univ : Finset (Finset V)).card ≤ 2^(c*q^2) := h.2
    have el : c*q^2 ≤ 4*Fast.exponent c q := by
      unfold Fast.exponent
      rw [Nat.mul_add _ (1 + _) _,Nat.mul_add _ 1 _,Nat.mul_one]
      omega
    have u : (univ : Finset (Finset V)).card ≤ b :=
      sub.trans ((Nat.pow_le_pow_right (by decide) el).trans (Nat.le_add_right _ _))
    change 0 + charge (univ : Finset (Finset V)).card ≤ 2*Fintype.card V*charge b
    rw [zero_add]
    exact (charge_mono u).trans (Nat.le_mul_of_pos_left _ (by positivity))
  | some D =>
    have cap : ∀ l r, (table D l).card * (table D r).card ≤ b := h.2.2
    have hh := cap (tree V) (tree V)
    have ct : (table D (tree V)).card ≤ b :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by rw [sq]; exact hh)
    have t := (balanced (V := V)).choose_spec
    have hv := all_joins D b cap (tree V) t.2.1
    have hu : nodes (tree V) = univ := t.1
    rw [hu,card_univ] at hv
    change (build D (tree V)).2 + charge (build D (tree V)).1.card ≤ _
    rw [table_eq]
    exact (Nat.add_le_add_left (charge_mono ct) _).trans hv

end GraphRegularity.DPTime
