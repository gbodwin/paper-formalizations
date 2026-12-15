import OnlineReachabilityPreservers.ElmEnvelope

/-! An exponent of one twelfth on the vertex-heavy side. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Comparison Real
noncomputable section
variable {x y z : ℝ} {n p B : ℕ}

def price (x y : ℝ) :=
  Cedar.upper x y - max (Cedar.lower (max x y) (min x y)) (floorLog x y)

theorem estimate (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B) :
    max (Cedar.lower (max (log n) (log p)) (min (log n) (log p))) (floorLog (log n) (log p)) ≤
      log (7077888*(B:ℝ)) :=
  max_le (Cedar.estimate hn hp full) (floor_bound hn hp full)

theorem left (hy : 0 ≤ y) (le : y ≤ x) :
    price x y ≤ 1/12*x := by
  unfold price Cedar.upper Cedar.lower Cedar.floorLog floorLog
  rw [max_eq_left le,min_eq_right le,sub_le_iff_le_add]
  generalize h : max (max x (max (2/3*x+1/2*y) (max (1/4*x+y) (min (3/10*x+y) (x+y/8)))))
    (min (2/7*x+y) (x+y/6)) = z
  have sides := le_of_eq h
  rw [max_le_iff,max_le_iff,max_le_iff,max_le_iff,min_le_iff,min_le_iff] at sides
  rcases sides with ⟨⟨a,b,c,d|d⟩,e|e⟩ <;> apply max_le <;> first | linarith | apply max_le <;> linarith

theorem values : price 3 2 = 1/4 ∧ price 7 6 = 983/2500 ∧
    Cedar.price 7 6 - price 7 6 = 1/4 := by
  norm_num [price,Cedar.price,Cedar.upper,Cedar.lower,Cedar.floorLog,floorLog,max_def,min_def]

end

end OnlineReachabilityPreservers.Elm
