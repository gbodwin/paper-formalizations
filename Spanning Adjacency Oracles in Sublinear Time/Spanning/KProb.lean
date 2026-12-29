import Spanning.KSeries
import Spanning.KFloor

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Bounds State Finset
variable {n L R k : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

theorem roll_count (h : Limits n L R) (ks : k ≤ n) :
    k*perStage n L (k*R) (L*99) ≤ n^18 := by
  have large := h.nLarge
  have ls := h.basic.2.1
  have rs : R ≤ n*(2*n) := h.Rs.trans (Nat.mul_le_mul ls (by omega))
  unfold perStage
  calc
    _ ≤ n*((3*n)*n*(3*(n*(n*(2*n)))*(n*99))) := by gcongr; omega
    _ = 1782*n^7 := by ring
    _ ≤ n^11*n^7 := Nat.mul_le_mul_right _ (le_trans (b := 2^11) (by decide)
      (Nat.pow_le_pow_left large _))
    _ = _ := (pow_add n 11 7).symm

theorem error_bound (h : Limits n L R) (ks : k ≤ n) :
    (k:ℚ)/n^97 + ((k*perStage n L (k*R) (L*99):ℕ):ℚ) * err n ≤ 1/(n:ℚ)^81 := by
  have large := h.nLarge
  have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have c : ((k*perStage n L (k*R) (L*99):ℕ):ℚ) ≤ (n:ℚ)^18 := by
    exact_mod_cast roll_count h ks
  have d : (k:ℚ)*n^3 ≤ (n:ℚ)^18 := by
    exact_mod_cast (show k*n^3 ≤ n^18 from calc
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ ks
      _ = n^4 := by ring
      _ ≤ n^18 := Nat.pow_le_pow_right (by omega) (by decide))
  have b : (2:ℚ) ≤ n := by exact_mod_cast large
  rw [err,← div_eq_mul_one_div,← mul_div_mul_right _ _ (show (n:ℚ)^3 ≠ 0 by positivity),
    ← pow_add,show 97+3 = 100 by rfl,← add_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  calc
    _ ≤ (2*(n:ℚ)^18)*(n:ℚ)^81 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ ((n:ℚ)*(n:ℚ)^18)*(n:ℚ)^81 := by gcongr
    _ = _ := by ring

open Classical in
theorem finite_loss (I : Input n) (o : Order n) (hn : 2 ≤ n) (ks : k ≤ n)
    (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := factor (resolution ε n) L
    (construct I o L R (L*99) k 0 []).loss (fun ds => ¬Good I ε k ds) ≤ 1/(n:ℚ)^81 := by
  intro L R
  have h := limits_for hn ep
  have q := series_loss h Linked.nil I o R (L*99) k 0 k (by omega) h.rp
    (Nat.mul_pos h.basic.1 (by decide)) (fun ds => ¬Good I ε k ds)
    (fun zs => ¬successK I.graph ε L k zs) Dice.done
  have rem : remaining I.graph [] = I.graph := by ext; simp [remaining]
  rw [rem] at q
  refine le_trans (q ?_) (le_trans (add_le_add (ideal_loss I k hn ep es) le_rfl)
    (error_bound h ks))
  intro ds zs linked
  rw [List.append_nil] at linked
  by_cases ok : successK I.graph ε L k zs
  · simp [Op.loss,Dice.prob,ok,quality linked ok]
  · simp only [Op.loss,Dice.prob,ok,not_false_eq_true,ite_true]
    split <;> norm_num

end Spanning.CertRead
