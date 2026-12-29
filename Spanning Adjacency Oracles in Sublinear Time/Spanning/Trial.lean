import Spanning.Budget

/-! Condition on the group and the choice of neighbor for each possible
accepted vertex. Only fresh uniform slot, threshold, and coin remain.
The lower bound is uniform over these choices and all continuations. -/
namespace Spanning.Sampling
open Finset

abbrev Lot := ℕ × ℕ × ℕ

def lots (m B : ℕ) : Finset Lot := range m ×ˢ (range B ×ˢ range 2)

theorem lots_card (m B : ℕ) : (lots m B).card = m * (B*2) := by
  simp [lots]

structure Trial (V : Type) where
  row : Packed V
  degree : V → ℕ
  members : Finset V
  i : ℕ
  good : row.Valid members degree
  size : Band members degree (2^(i+1))
  double : V → Bool

namespace Trial
variable {V S : Type}

def choices (t : Trial V) := lots t.row.count (2^(t.i+1))

def returns (t : Trial V) (u : Lot) : Bool :=
  let x := t.row.slot u.1
  decide (u.2.1 < t.degree x) && (decide (u.2.2 = 0) || !(t.double x))

theorem live (t : Trial V) : 0 < t.choices.card := by
  rw [choices,lots_card,t.good.size]
  exact Nat.mul_pos (card_pos.mpr t.size.live) (Nat.mul_pos (Nat.two_pow_pos _) (by decide))

theorem quarter (t : Trial V) :
    t.choices.card ≤ 4*(t.choices.filter fun u => t.returns u = true).card := by
  let A := range t.row.count ×ˢ (range (2^t.i) ×ˢ ({0} : Finset ℕ))
  have sub : A ⊆ t.choices.filter fun u => t.returns u = true := by
    intro u hu
    simp only [A,mem_product,mem_range,mem_singleton] at hu
    obtain ⟨slot,low,coin⟩ := hu
    have h := (t.size.deg _ (t.good.read _ slot).1).1
    rw [pow_succ] at h
    have lt : u.2.1 < t.degree (t.row.slot u.1) := by omega
    apply mem_filter.mpr
    constructor
    · simp only [choices,lots,mem_product,mem_range]
      rw [pow_succ]
      omega
    · simp [returns,lt,coin]
  apply le_trans _ (Nat.mul_le_mul_left 4 (card_le_card sub))
  rw [choices,lots_card]
  simp only [A,card_product,card_range,card_singleton]
  exact le_of_eq (by ring)

def chain (atStep : S → Trial V) (next : S → Lot → S) : Source S Lot where
  choices s := (atStep s).choices
  mass s _ := 1/((atStep s).choices.card : ℚ)
  result s := (atStep s).returns
  next := next

theorem law (atStep : S → Trial V) (next : S → Lot → S) :
    (chain atStep next).Law := by
  constructor
  · intro s _ _
    exact one_div_nonneg.mpr (Nat.cast_nonneg _)
  · intro s
    have pos : (0:ℚ) < (atStep s).choices.card := by exact_mod_cast (atStep s).live
    simp [chain,div_eq_mul_inv,pos.ne']
  · intro s
    have pos : (0:ℚ) < (atStep s).choices.card := by exact_mod_cast (atStep s).live
    change (1:ℚ)/4 ≤ ∑ i ∈ (atStep s).choices,
      if (atStep s).returns i = true then 1/((atStep s).choices.card : ℚ) else 0
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
    rw [le_div_iff₀ pos]
    have h : ((atStep s).choices.card : ℚ) ≤
        4*((atStep s).choices.filter fun u => (atStep s).returns u = true).card := by
      exact_mod_cast (atStep s).quarter
    linarith

theorem aggregate (atStep : S → Trial V) (next : S → Lot → S) (j d : ℕ) (s : S) :
    (chain atStep next).missing (8*(d+j)) d s * 2^j ≤ 1 :=
  Source.enough _ (law atStep next) _ _ _

end Trial
end Spanning.Sampling
