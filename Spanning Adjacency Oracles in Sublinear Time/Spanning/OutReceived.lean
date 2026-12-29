import Spanning.OutFair

namespace Spanning.Out
open Finset Shuffle Levels Random
variable {n c C d M : ℕ}

def strip (d : ℕ) (z : Runs n (extra n+1)) :=
  fun i => shorten (fun _ => d) (z i)

def Received (I : Input n) (d M : ℕ) (x : SeedFor I d) :=
  ∃ z ∈ inputRanks I (extra n), Quality I d M z ∧ (ranks I d x).val = some (strip d z)

open Classical in
theorem receive (source : Holm c C) (I : Input n) (hn : 2 ≤ n)
    (dp : 0 < d) (cut : c*Nat.clog 2 n ≤ d) (enough : 2*C*n ≤ d*(M+1)) :
    n^93*(univ.filter fun x : SeedFor I d => ¬Received I d M x).card ≤
      Fintype.card (SeedFor I d) := by
  let k := extra n
  let E := inputRanks I k
  let f := fun a => if ∃ z ∈ E, Quality I d M z ∧ a = some (strip d z) then (0:ℚ) else 1
  let g := fun z : Runs n (k+1) => if Quality I d M z then (0:ℚ) else 1
  have h := repeated source I hn (k+1) dp cut enough
  have u : n^94 ≤ 2^(k+1) := by
    apply le_trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) 94)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have live : E.Nonempty := Fintype.piFinset_nonempty.mpr fun _ => batch_live I
  have ideal : Program.ideal f (roll I d k) ≤ 1/((n^94:ℕ):ℚ) := by
    rw [roll,ranks_ideal]
    apply le_trans _ (Shuffle.indicator live _ (Nat.pow_pos (by omega)) (Quality I d M)
      g ((Nat.mul_le_mul_right _ u).trans h) (fun _ _ => rfl))
    unfold expectation
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro z hz
    change f (some (strip d z)) ≤ g z
    by_cases a : Quality I d M z
    · have yes : ∃ w ∈ E, Quality I d M w ∧ some (strip d z) = some (strip d w) := ⟨z,hz,a,rfl⟩
      simp only [f,g,a,yes,ite_true,le_refl]
    · simp only [f,g,a,ite_false]
      split <;> norm_num
  have depthOk := roll_depth I d k
  apply Price.tail_of_indicator (Nat.pow_pos (by omega)) _
    (fun x => f (ranks I d x).val)
  · intro x
    apply le_of_eq
    exact if_congr (show Received I d M x ↔ ∃ z ∈ E,
      Quality I d M z ∧ (ranks I d x).val = some (strip d z) from Iff.rfl) rfl rfl
  simp only [ranks,(rank_steps ..).1]
  rw [fixed_law _ f (by simp [f]) depthOk]
  apply le_trans (Program.compare (by intro a; unfold f; split <;> norm_num) _ depthOk)
  exact (add_le_add ideal le_rfl).trans (depth_error I d hn)

end Spanning.Out
