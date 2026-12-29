import GraphRegularity.Appendix
noncomputable section
open Finset
namespace GraphRegularity.ScanFailure
open Appendix

def entries (p : I × I) : ℤ :=
  if p.1 = 0 then (if p.2 = 2 then 4 else -4)
  else if p.2 = 0 then (if p.1 = 2 then 4 else -4) else 3

def A : Mat I := fun p => (entries p : ℝ)
def signed (b : Bool) : Mat I := if b then A else -A
def target : I → Bool := fun i => decide (i ≠ 0)
def win : Cut I := (target,target)
def size (C : Cut I) := vol unitD C.1 * vol unitD C.2
def scoreOf (C : Cut I) := rect A C / Real.sqrt (size C)
def sumZ (C : Cut I) : ℤ := ∑ p, if inside C p then entries p else 0

theorem symmetric (p : I × I) : A p.swap = A p := by
  have h : ∀ q : I × I, entries q.swap = entries q := by decide
  simp [A,h]

theorem shifted_positive (b : Bool) (l : ℝ) (hl : 4 < l) (p : I × I) :
    0 < signed b p + l * (unitD p.1 * unitD p.2) := by
  cases b <;> simp [signed,A,entries,unitD] <;> split_ifs <;> norm_num <;> linarith

theorem wins : size win = 4 ∧ scoreOf win = 6 := by
  have h : size win = 4 := by
    norm_num [size,win,target,vol,unitD,I,Fin.sum_univ_succ]
  rw [scoreOf,h,show (4:ℝ) = 2*2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  norm_num [rect,inside,win,target,A,entries,I,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem vol_count (s : I → Bool) : vol unitD s = (count s : ℝ) := by
  simp [vol,unitD,count]

def Guess (u : ℝ) := u = 1 ∨ u = 2 ∨ u = 3

theorem admissible (s : I → Bool) (hs : 0 < vol unitD s) : Guess (vol unitD s) := by
  have h : ∀ a : I → Bool, 0 < count a → count a = 1 ∨ count a = 2 ∨ count a = 3 := by
    decide +kernel
  rw [vol_count] at hs ⊢
  unfold Guess
  exact_mod_cast h s (by exact_mod_cast hs)

set_option maxHeartbeats 4000000 in
theorem enumeration16 : ∀ C : Cut I, 0 < count C.1 * count C.2 → C ≠ win →
    3 * sumZ C ^ 2 ≤ 100 * (count C.1 * count C.2) := by
  decide +kernel

theorem gap (C : Cut I) (hc : 0 < size C) (hne : C ≠ win) :
    3 * scoreOf C ^ 2 ≤ 100 := by
  have he : rect A C = (sumZ C : ℝ) := by simp [rect,A,sumZ]
  rw [scoreOf,div_pow,Real.sq_sqrt hc.le,← mul_div_assoc,div_le_iff₀ hc,he]
  rw [size,vol_count,vol_count] at hc ⊢
  exact_mod_cast enumeration16 C (by exact_mod_cast hc) hne

theorem strict_loss (C : Cut I) (hc : 0 < size C) (hne : C ≠ win) :
    |scoreOf C| < scoreOf win := by
  rw [wins.2]
  exact abs_lt_of_sq_lt_sq (by linarith [gap C hc hne]) (by norm_num)

theorem maximum (C : Cut I) (hc : 0 < size C) : |scoreOf C| ≤ 6 := by
  by_cases h : C = win
  · rw [h,wins.2,abs_of_pos (by norm_num : (0:ℝ)<6)]
  simpa [wins.2] using (strict_loss C hc h).le

end GraphRegularity.ScanFailure
