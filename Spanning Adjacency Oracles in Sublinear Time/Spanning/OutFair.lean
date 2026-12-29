import Spanning.OutRandom

namespace Spanning.Out
open Finset Shuffle Levels Random
variable {n c C d M : ℕ}

abbrev SeedFor (I : Input n) (d : ℕ) :=
  Seed (trials n) (Nat.clog 2 n) (depth I d (extra n))

def ranks (I : Input n) (d : ℕ) (x : SeedFor I d) :=
  decodeRanks x (roll I d (extra n))

def Covers (I : Input n) (d M : ℕ) (a : Option (Runs n (extra n+1))) :=
  ∃ z, a = some z ∧ Quality I d M z

theorem clipped (I : Input n) (d M : ℕ) (z : Runs n (extra n+1)) :
    Covers I d M (some (fun i => shorten (fun _ => d) (z i))) ↔ Quality I d M z := by
  constructor
  · rintro ⟨y,e,m⟩
    have eq := Option.some.inj e
    subst y
    unfold Quality at m
    rw [listed_short] at m
    exact m
  · intro a
    refine ⟨_,rfl,?_⟩
    unfold Quality
    rw [listed_short]
    exact a

open Classical in
theorem fair (source : Holm c C) (I : Input n) (hn : 2 ≤ n)
    (dp : 0 < d) (cut : c*Nat.clog 2 n ≤ d) (enough : 2*C*n ≤ d*(M+1)) :
    n^93*(univ.filter fun x : SeedFor I d => ¬Covers I d M (ranks I d x).val).card ≤
      Fintype.card (SeedFor I d) := by
  let k := extra n
  let f := fun a => if Covers I d M a then (0:ℚ) else 1
  have h := repeated source I hn (k+1) dp cut enough
  have u : n^94 ≤ 2^(k+1) := by
    apply le_trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) 94)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have live : (inputRanks I k).Nonempty :=
    Fintype.piFinset_nonempty.mpr fun _ => batch_live I
  have ideal : Program.ideal f (roll I d k) ≤ 1/((n^94:ℕ):ℚ) := by
    rw [roll,ranks_ideal]
    apply Shuffle.indicator live _ (Nat.pow_pos (by omega)) (Quality I d M)
      _ ((Nat.mul_le_mul_right _ u).trans h)
    intro z _
    simp only [Program.ideal,f]
    exact if_congr (clipped I d M z) rfl rfl
  have depthOk := roll_depth I d k
  apply Price.tail_of_indicator (Nat.pow_pos (by omega)) _
    (fun x => f (ranks I d x).val) (fun _ => le_rfl)
  simp only [ranks,(rank_steps ..).1]
  rw [fixed_law _ f (by simp [f,Covers]) depthOk]
  apply le_trans (Program.compare (by intro a; unfold f; split <;> norm_num) _ depthOk)
  exact (add_le_add ideal le_rfl).trans (depth_error I d hn)

end Spanning.Out
