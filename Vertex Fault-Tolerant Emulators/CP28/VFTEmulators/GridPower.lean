import VFTEmulators.StreamTransfer
namespace VFTEmulators.Stream
noncomputable section
variable {D Q m t : ℕ}

def grid (D Q : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => Q
  | t+1,m =>
    let z := grid D Q t (m/2)
    if m%2 = 0 then z*z / Q else (z*z*(D-1)) / (Q*D)

theorem lower_grid (A B Q : ℕ) (hb : 0 < B) (hq : 0 < Q) :
    ((A/B : ℕ):ℚ)/Q ≤ (A:ℚ)/B/Q ∧
      (A:ℚ)/B/Q ≤ ((A/B : ℕ):ℚ)/Q + 1/Q := by
  have pos : (0:ℚ) < B := by positivity
  have down : ((A/B : ℕ):ℚ) ≤ (A:ℚ)/B := by
    rw [le_div_iff₀ pos]
    exact_mod_cast (Nat.div_mul_le_self A B)
  have up : (A:ℚ)/B ≤ ((A/B : ℕ):ℚ)+1 := by
    rw [div_le_iff₀ pos]
    exact_mod_cast (show A ≤ (A/B+1)*B by
      rw [Nat.add_mul,one_mul,mul_comm]; have := Nat.div_add_mod A B
      have := Nat.mod_lt A hb;omega)
  rw [← add_div]
  exact ⟨div_le_div_of_nonneg_right down (by positivity),div_le_div_of_nonneg_right up (by positivity)⟩

theorem prob_range (hd : 0 < D) (m : ℕ) : 0 ≤ prob D m ∧ prob D m ≤ 1 := by
  have one : (1:ℚ) ≤ D := by exact_mod_cast hd
  have nn := sub_nonneg.mpr one
  rw [prob,← div_pow]
  have le : ((D:ℚ)-1)/D ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith
  exact ⟨by positivity,pow_le_one₀ (by positivity) le⟩

theorem prob_split (_hd : 0 < D) (m : ℕ) :
    prob D m = prob D (m/2)*prob D (m/2) * prob D (m%2) := by
  simp only [prob,← div_pow,← pow_add]
  congr 1;omega

theorem grid_step (hd : 0 < D) (hq : 0 < Q) (m t : ℕ) :
    let x := ((grid D Q t (m/2) : ℕ):ℚ)/Q
    let y := ((grid D Q (t+1) m : ℕ):ℚ)/Q
    y ≤ x*x*prob D (m%2) ∧ x*x*prob D (m%2) ≤ y + 1/Q := by
  let z := grid D Q t (m/2)
  dsimp only
  simp only [grid]
  by_cases even : m%2 = 0
  · rw [ite_eq_left even,even,prob,pow_zero,pow_zero]
    have eq : (z:ℚ)/Q*((z:ℚ)/Q)*(1/1) = ((z*z:ℕ):ℚ)/Q/Q := by
      push_cast;ring
    rw [eq]
    exact lower_grid _ _ _ hq hq
  rw [ite_eq_right even,show m%2 = 1 by omega,prob,pow_one,pow_one]
  have eq : (z:ℚ)/Q*((z:ℚ)/Q)*(((D:ℚ)-1)/D) =
      ((z*z*(D-1):ℕ):ℚ)/(↑(Q*D:ℕ):ℚ)/Q := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one]
    ring
  rw [eq]
  exact lower_grid _ _ _ (by positivity) hq

theorem grid_error (hd : 0 < D) (hq : 0 < Q) (t m : ℕ) (size : m < 2^t) :
    let y := (grid D Q t m:ℚ)/Q
    y ≤ prob D m ∧ prob D m - y ≤ 3^t / (Q:ℚ) := by
  induction t generalizing m with
  | zero =>
    have : m = 0 := by simpa using size
    have nz : (Q:ℚ) ≠ 0 := by positivity
    simp [this,grid,prob,div_self nz]
  | succ t ih =>
    obtain ⟨lb,ub⟩ := ih (m/2) (by rw [pow_succ] at size;omega)
    obtain ⟨down,up⟩ := grid_step hd hq m t
    let x := (grid D Q t (m/2):ℚ)/Q
    let p := prob D (m/2)
    let r := prob D (m%2)
    have x0 : 0 ≤ x := by unfold x;positivity
    have x1 : x ≤ p := lb
    have p1 : p ≤ 1 := (prob_range hd _).2
    have r0 : 0 ≤ r := (prob_range hd _).1
    have r1 : r ≤ 1 := (prob_range hd _).2
    have sq : x*x ≤ p*p := mul_self_le_mul_self x0 x1
    have gap : p*p*r - x*x*r ≤ 2*(p-x) := by
      rw [← sub_mul]
      have a := mul_le_mul_of_nonneg_left r1 (sub_nonneg.mpr sq)
      have b := mul_le_mul_of_nonneg_left (show p+x ≤ 2 by linarith) (sub_nonneg.mpr x1)
      nlinarith only [a,b]
    have step : (1:ℚ)/Q ≤ 3^t/(Q:ℚ) :=
      div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
    rw [prob_split hd m,pow_succ,mul_comm _ (3:ℚ),mul_div_assoc]
    refine ⟨down.trans (mul_le_mul_of_nonneg_right sq r0),?_⟩
    dsimp only [r,p,x] at gap
    linarith only [gap,ub,up,step]
end
end VFTEmulators.Stream
