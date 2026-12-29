import Spanning.RootAvailable
import Spanning.GrowthRoot
import Spanning.GrowthTrade
import Spanning.RegularTrade

namespace Spanning.Stage
open Multi Color Scan Scales Analysis

theorem real_scale :
    ∃ t e q, Poly t ∧ Poly e ∧ Poly q ∧ ∀ (n : ℕ) (I : Input n) (hn : 2 ≤ n) (m : Mode),
      rare (n^92) (AtScale I hn m (t n) (e n) (q n) (root n 2) (root n (degreePower m))) := by
  obtain ⟨t,e,q,a,b,c,h⟩ := family_scale (K := ℝ)
  refine ⟨t,e,q,a,b,c,fun n I hn m => ?_⟩
  obtain ⟨p,u⟩ := root_nat (show 1 ≤ n by omega) (show 0 < 2 by decide)
  obtain ⟨w,v⟩ := root_nat (show 1 ≤ n by omega) (show 0 < degreePower m by cases m <;> decide)
  exact h n I hn m _ _ p u w v

theorem real_trade {n : ℕ} (I : Input n) (hn : 2 ≤ n) {r : ℝ} (rp : 1 ≤ r) :
    let d := (volume I.graph : ℝ)/n
    let s := root d 2
    let b := root n 2
    let c := root n 3
    let δ := realCut I hn b
    let γ := realCut I hn c
    rare (n^92) (Trade I hn .three d s b r (threeFactor n*((n:ℝ)^2/δ+(n:ℝ)^2/r))) ∧
    rare (n^92) (Trade I hn .five d s c r
      (fiveFactor n*((n:ℝ)^2/γ^2+(n:ℝ)^2/(r*γ)+n))) := by
  intro d s b c δ γ
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have avg : (volume I.graph:ℝ) = n*d := (mul_div_cancel₀ _ pos.ne').symm
  obtain ⟨dp,dr,_⟩ := root_spec (show 0 ≤ d from div_nonneg (Nat.cast_nonneg _) pos.le)
    (show 0 < 2 by decide)
  obtain ⟨bp,be⟩ := root_nat (show 1 ≤ n by omega) (show 0 < 2 by decide)
  obtain ⟨cp,ce⟩ := root_nat (show 1 ≤ n by omega) (show 0 < 3 by decide)
  exact ⟨trade_three I hn dp dr avg rp bp be,trade_five I hn dp dr avg rp cp ce⟩

end Spanning.Stage

namespace Spanning.Price
open Multi Regular Analysis Finset

open Classical in
theorem real_regular {n : ℕ} {I : Input n} {D C : ℝ} (m : Mode) (hn : 1 < n)
    (p : Band I.graph D C) :
    let r := root n (degreePower m)
    let c := ⌈C⌉₊
    n^21*(univ.filter fun x : Seed n C r =>
      ¬Limits m I r ((rootFactor m c n:ℝ)*(n*r))
        (workFactor c n) (runRoot m p (root_nat hn.le
          (show 0 < degreePower m by cases m <;> decide)).1 x)).card ≤ Fintype.card (Seed n C r) := by
  obtain ⟨rp,eq⟩ := root_nat hn.le (show 0 < degreePower m by cases m <;> decide)
  apply root_regular m hn p rp
  cases m <;> exact eq

end Spanning.Price
