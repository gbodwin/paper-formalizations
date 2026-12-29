import OptimalInner.MoveEstimate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Claim 7.17. Group consecutive same-stripe moves in disjoint pairs.
At most one unpaired move per run and one wrong-source move per costly
predecessor have to be charged. -/
namespace OptimalInner.Move
noncomputable section

inductive Kind where
  | costly
  | wrong
  | sameStripe
  deriving DecidableEq

structure Entry where
  kind : Kind
  cost : ℝ

def total : List Entry → ℝ
  | [] => 0
  | e :: es => e.cost + total es

def count : List Entry → ℕ
  | [] => 0
  | e :: es => if e.kind = .costly then count es + 1 else count es

def valid (H L : ℝ) : List Entry → Prop
  | [] => True
  | e :: es =>
      (e.kind = .costly → H ≤ e.cost) ∧
      -L ≤ e.cost ∧
      (∀ f tail, es = f :: tail →
        (f.kind = .wrong → e.kind = .costly) ∧
        (e.kind = .sameStripe → f.kind = .sameStripe → 0 ≤ e.cost + f.cost)) ∧
      valid H L es

def chargeable : List Entry → ℝ → ℝ
  | [], _ => 0
  | e :: _, L => if e.kind = .wrong then 2*L else L

theorem reserve {L : ℝ} (hL : 0 ≤ L) (xs : List Entry) :
    0 ≤ chargeable xs L ∧ chargeable xs L ≤ 2*L := by
  cases xs with
  | nil => simp [chargeable,hL]
  | cons e es =>
    rw [chargeable]
    split <;> constructor <;> linarith

theorem limited {H L : ℝ} {e : Entry} {es : List Entry}
    (h : valid H L (e :: es)) (hL : 0 ≤ L) (he : e.kind ≠ .costly) :
    chargeable es L ≤ L := by
  cases es with
  | nil => exact hL
  | cons f fs =>
    have hf : f.kind ≠ .wrong := fun hw => he ((h.2.2.1 f fs rfl).1 hw)
    simp [chargeable,hf]

theorem amortize {H L : ℝ} (hL : 0 ≤ L) (xs : List Entry) (h : valid H L xs) :
    (count xs : ℝ)*(H-2*L) ≤ total xs + chargeable xs L := by
  match xs with
  | [] => simp [count,total,chargeable]
  | e :: es =>
    have rest : valid H L es := h.2.2.2
    have ih := amortize hL es rest
    by_cases he : e.kind = .costly
    · rw [count,ite_eq_left he,Nat.cast_add,Nat.cast_one,total]
      linarith only [ih,h.1 he,(reserve hL es).2,(reserve hL (e :: es)).1]
    rw [count, ite_eq_right he,total,chargeable]
    have hlim := limited h hL he
    by_cases hw : e.kind = .wrong
    · rw [ite_eq_left hw]
      linarith only [ih,hlim,h.2.1]
    rw [ite_eq_right hw]
    have hs : e.kind = .sameStripe := by cases h' : e.kind <;> simp_all
    cases es with
    | nil =>
      simp only [count,Nat.cast_zero,zero_mul,total,add_zero]
      linarith only [h.2.1]
    | cons f fs =>
      obtain ⟨hw',hp⟩ := h.2.2.1 f fs rfl
      have hn : f.kind ≠ .wrong := fun h' => he (hw' h')
      by_cases hf : f.kind = .costly
      · have ih' := amortize hL fs rest.2.2.2
        rw [count,ite_eq_left hf,Nat.cast_add,Nat.cast_one,total]
        linarith only [h.2.1,rest.1 hf,ih',(reserve hL fs).2]
      have hs' : f.kind = .sameStripe := by cases h' : f.kind <;> simp_all
      have ih' := amortize hL fs rest.2.2.2
      rw [count,ite_eq_right hf,total]
      linarith only [hp hs hs',ih',limited rest hL hf]
termination_by xs.length

theorem charge_bound {H L : ℝ} (hL : 0 ≤ L) (large : 8*L ≤ H)
    (xs : List Entry) (h : valid H L xs) (event : 0 < count xs) :
    H ≤ 2*total xs := by
  have hp : (1 : ℝ) ≤ count xs := by exact_mod_cast event
  have he := mul_le_mul_of_nonneg_right hp (show 0 ≤ H-2*L by linarith)
  linarith only [amortize hL xs h,(reserve hL xs).2,he,large]

/-- Telescoping for a sequence of coordinates indexed by actual moves.
Normalization is written as an equality after clearing the denominator. -/
theorem telescope (D' rate : ℝ) (pos len : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (D'*len i - rate*(pos (i+1)-pos i))) =
      D'*(∑ i ∈ Finset.range n, len i) - rate*(pos n-pos 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

end
end OptimalInner.Move
