import Spanning.RankFair
import Spanning.RankMeter

namespace Spanning.Shuffle
open Random Color
variable {n D C r : ℕ}

def coinsRun (I : Input n) (dp : 0 < D) (C r : ℕ) (x : Coins n C r) :=
  decodeRanks x (lottery I dp (samples n C r))

theorem charged_regular (I : Input n) (m : Mode) (hn : 1 < n)
    (dp : 0 < D) (cp : 0 < C) (rp : 0 < r) (b : r ≤ C*D)
    (lower : ∀ v, D ≤ C*deg I.graph v) (upper : ∀ v, deg I.graph v ≤ C*D) :
    (∀ x : Coins n C r, (coinsRun I dp C r x).steps ≤
        slots n C r * effort (25*Nat.clog 2 n) (width n C) + 1) ∧
    average (fun x : Coins n C r => penalty I m D C r (coinsRun I dp C r x).val) ≤
      1/((n^21:ℕ):ℚ) := by
  refine ⟨fun x => (rank_steps x (lottery I dp (samples n C r))).2,?_⟩
  refine le_trans (le_of_eq (average_congr _ _ ?_))
    (fair_regular I m hn dp cp rp b lower upper)
  intro x
  rw [coinsRun,(rank_steps ..).1]
  rfl

end Spanning.Shuffle
