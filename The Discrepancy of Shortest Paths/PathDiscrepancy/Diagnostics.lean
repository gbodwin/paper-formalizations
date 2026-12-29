import Mathlib.Data.Finset.Card

/-! Checks on the literal statements, distinct from positive proof coverage. -/
namespace PathDiscrepancy.Diagnostics

/-- Count outcomes of a fair coin in event C. Divide by 2 to get its probability.
One branch returns the exact answer x, the other the fixed public answer d. -/
def hits {Y : Type*} (d x : Y) (C : Y → Prop) [DecidablePred C] : ℕ :=
  (if C d then 1 else 0) + (if C x then 1 else 0)

/-- Corollaries 9.1 and D.1. For arbitrary pairs of inputs, and all events,
the doubled probabilities obey the privacy inequality with multiplier 1 and δ=1/2.
Thus they also obey it for every larger multiplier, including exp(1). -/
theorem privateCoin {Y : Type*} (d x y : Y) (C : Y → Prop) [DecidablePred C] :
    hits d x C ≤ hits d y C + 1 := by
  unfold hits
  split_ifs <;> omega

theorem exactCoin {Y : Type*} [DecidableEq Y] (d x : Y) :
    1 ≤ hits d x (fun z => z = x) := by
  unfold hits
  simp

/-- Proposition 5.8, pp. 20–21. First cover ends at 9. The second cover
skips 9. Indexing virtual pairs along this cover gives equal signs at
the two real edges shared with the second input path. -/
def consecutive (l : List ℕ) : List (ℕ × ℕ) := l.zip l.tail

def second := [4, 5, 9, 6, 7]
def secondCover := second.filter (fun v => ! [1, 2, 3, 9].contains v)

theorem coverGap :
    secondCover = [4, 5, 6, 7] ∧
    ((consecutive secondCover).zip ([1,-1,1] : List ℤ) |>.filter
      (fun e => (consecutive second).contains e.1) |>.map Prod.snd |>.sum) = 2 := by
  decide

end PathDiscrepancy.Diagnostics
