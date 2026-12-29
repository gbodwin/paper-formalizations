import Spanning.LevelRowTime

namespace Spanning.Levels
open Shuffle Finset
variable {n k j : ℕ} {I : Input n} {m : Vertex n → ℕ}

def unitsCost (n j : ℕ) := priceFactor n j + (260+50*height n)

theorem finish_bound (hn : 2 ≤ n) (p : ℕ) (m : Vertex n → ℕ)
    (u : Requests n) {x : InputData n k} (h : x.2 ∈ inputRanks I k) :
    (finish I p m u (clipAll m x)).steps ≤
      workUnits I k m*(41+36*Nat.clog 2 n) + workUnits I k m*(260+50*height n) := by
  unfold finish
  split
  · exact Nat.zero_le _
  · rename_i s e
    unfold realize at e
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp e
    refine Nat.add_le_add (read_cost h m) ?_
    refine (material_steps _ u).trans ((limit_simple hn k _).trans ?_)
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (populated h m a) _)

theorem machine_bound (hn : 2 ≤ n) (p : ℕ) (z : Toss I k j m) (u : Requests n) :
    (machine I k j p m z u).steps ≤ workUnits I k m * unitsCost n j := by
  have a₁ : allocated I k m ≤ workUnits I k m := by
    unfold allocated workUnits
    rw [add_comm _ (k*n)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_succ k)) _
  have a₂ : (k+1)*n ≤ workUnits I k m := Nat.le_add_right _ _
  have a₃ : n ≤ workUnits I k m := (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans a₂
  have g : (generate I k j m z).steps ≤ workUnits I k m*effort j j+1 :=
    (rank_steps z _).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ a₁) _)
  have a₄ := Nat.zero_le (workUnits I k m*height n)
  have a₅ := Nat.zero_le (workUnits I k m*Nat.clog 2 n)
  unfold machine
  dsimp only
  split
  · unfold overhead unitsCost priceFactor
    linarith
  · rename_i y e
    obtain ⟨x,h,rfl⟩ := actual_ticket e
    have a₆ := finish_bound hn p m u (mem_product.mp h).2
    unfold overhead unitsCost priceFactor
    linarith

end Spanning.Levels
