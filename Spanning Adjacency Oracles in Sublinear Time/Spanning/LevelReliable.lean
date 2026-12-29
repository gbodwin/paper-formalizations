import Spanning.LevelDepth
import Spanning.RealWhp

namespace Spanning.Levels
open Finset Shuffle Random
variable {n k : ℕ}

abbrev Toss (I : Input n) (k j : ℕ) (m : Vertex n → ℕ) :=
  Seed j j (allocated I k m)

def generate (I : Input n) (k j : ℕ) (m : Vertex n → ℕ) (z : Toss I k j m) :=
  decodeRanks z (dealAll I k (Nat.two_pow_pos j) m)

open Classical in
theorem reliable (I : Input n) (m : Vertex n → ℕ) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (P : InputData n k → Prop) (Q : Option (InputData n k) → Prop) (fail : ¬Q none)
    (ok : ∀ x ∈ tickets I k (2^(Nat.clog 2 n*100)), P x → Q (some (clipAll m x)))
    (tail : n^94*((tickets I k (2^(Nat.clog 2 n*100))).filter fun x => ¬P x).card ≤
      (tickets I k (2^(Nat.clog 2 n*100))).card) :
    let j := Nat.clog 2 n*100
    n^93*(univ.filter fun x : Toss I k j m => ¬Q (generate I k j m x).val).card ≤
      Fintype.card (Toss I k j m) := by
  intro j
  let f := fun x => if Q x then (0:ℚ) else 1
  let g := fun x => if P x then (0:ℚ) else 1
  have wide : n ≤ 2^j := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  refine Price.tail_of_indicator (Nat.pow_pos (by omega)) _
    (fun x => f (generate I k j m x).val) (fun _ => le_rfl) ?_
  apply le_trans (all_fair I (Nat.two_pow_pos j) m j j wide le_rfl f
    (by simp [f,fail]) (by intro x; unfold f; split <;> norm_num))
  apply le_trans _ (allocation_loss I m hn le)
  apply add_le_add_left
  have h := Shuffle.indicator (tickets_live I k (Nat.two_pow_pos j)) _ (Nat.pow_pos (by omega))
    P g tail (fun _ _ => rfl)
  apply le_trans _ h
  unfold expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x hx
  by_cases a : P x
  · simp [g,f,a,ok x hx a]
  · simp only [g,f,a,ite_false]
    split <;> norm_num

end Spanning.Levels
