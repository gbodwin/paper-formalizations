import Spanning.LevelLottery
import Spanning.RankTransfer
import Spanning.RankMeter

namespace Spanning.Levels
open Finset Shuffle Random
variable {n k M : ℕ}

def clipAll (m : Vertex n → ℕ) (x : InputData n k) : InputData n k :=
  (x.1,fun i => shorten m (x.2 i))

def tickets (I : Input n) (k M : ℕ) :=
  inputGrid n k M ×ˢ inputRanks I k

theorem tickets_live (I : Input n) (k : ℕ) (pos : 0 < M) : (tickets I k M).Nonempty :=
  (Fintype.piFinset_nonempty.mpr (fun _ =>
    Fintype.piFinset_nonempty.mpr (fun _ => ⟨0,mem_range.mpr pos⟩))).product
      (Fintype.piFinset_nonempty.mpr fun _ => batch_live I)

theorem dealAll_ideal (loss : Option (InputData n k) → ℚ)
    (I : Input n) (pos : 0 < M) (m : Vertex n → ℕ) :
    Program.ideal loss (dealAll I k pos m) =
      expectation (tickets I k M) (fun z => loss (some (clipAll m z))) := by
  rw [dealAll,grid_ideal]
  simp only [ranks_ideal,Program.ideal,expectation,tickets,sum_product,card_product,
    Nat.cast_mul,Sampling.sum_rat_div,div_div,clipAll]
  rw [mul_comm]

theorem all_fair (I : Input n) (pos : 0 < M) (m : Vertex n → ℕ) (j w : ℕ)
    (wide : n ≤ 2^w) (fit : M ≤ 2^w)
    (loss : Option (InputData n k) → ℚ) (bad : loss none = 1) (nn : ∀ t, 0 ≤ loss t) :
    average (fun a : Seed j w (allocated I k m) => loss (decodeRanks a (dealAll I k pos m)).val) ≤
      expectation (tickets I k M) (fun z => loss (some (clipAll m z)))+
        (allocated I k m:ℚ)/2^j := by
  have h := dealAll_depth I k pos m wide fit
  simp only [(rank_steps ..).1]
  rw [fixed_law j loss bad h]
  apply le_trans (Program.compare nn j h)
  rw [dealAll_ideal]

end Spanning.Levels
