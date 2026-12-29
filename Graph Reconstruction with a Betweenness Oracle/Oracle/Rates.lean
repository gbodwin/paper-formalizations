import Oracle.Centers

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {n D i j c : ℕ}

def bits (n c : ℕ) := (c+32)*(Nat.log 2 n + 2)
def budget (n c : ℕ) := 8 * bits n c
def boost (j : ℕ) := Nat.log 2 j + 1

theorem budget_large (n c) : Nat.log 2 n + 2 ≤ budget n c := by
  unfold budget bits; nlinarith

theorem err_le (j : ℕ) : err (boost j) ≤ δ j / 3 := by
  unfold err boost δ
  rw [one_div_pow,one_div_pow]
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) j
  exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h.le)) (by norm_num)

theorem failure_small (d : D ≤ n+1) (j : ℕ) :
    failure (boost j) D n ≤ 18 * ((n:ℚ)+1)^3 * δ j := by
  have e : Nat.log 2 n+2 ≤ 2*(n+1) := by
    by_cases h : n = 0
    · simp [h]
    have := Nat.log_lt_self 2 h
    omega
  have z : depth D n + 1 ≤ 17*(n+1)^2 := by
    unfold depth
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 8 d) e]
  have zz : (depth D n:ℚ) + 1 ≤ 17*((n:ℚ)+1)^2 := by exact_mod_cast z
  have a : ((n-1 : ℕ):ℚ) ≤ (n:ℚ)+1 := by exact_mod_cast (show n-1 ≤ n+1 by omega)
  have := δpos j
  have := err_pos (boost j)
  unfold failure risk
  calc
    _ ≤ ((n:ℚ)+1) * (2*(δ j/3)) * (17*((n:ℚ)+1)^2) := by gcongr; exact err_le j
    _ ≤ _ := by nlinarith [show 0 ≤ ((n:ℚ)+1)^3 * δ j by positivity]

theorem limit_bound {s : ℕ} (hs : 0 < s) (hj : 0 < j) : limit s j ≤ 4*s*j^2 := by
  unfold limit
  nlinarith [show 0 < s*j^2 by positivity]

theorem error_envelope (d : D ≤ n+1) (hj : 0 < j) :
    loss21 (boost j) D n (Nat.sqrt n + 1) j ≤ 200*((n:ℚ)+1)^4 * (j:ℚ)^3 * δ j := by
  have sj : limit (Nat.sqrt n + 1) j ≤ 4*(n+1)*j^2 :=
    (limit_bound (Nat.succ_pos _) hj).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_self n))))
  have sz : (limit (Nat.sqrt n + 1) j:ℚ) ≤ 4*((n:ℚ)+1)*(j:ℚ)^2 := by exact_mod_cast sj
  have jj : (1:ℚ) ≤ j := by exact_mod_cast hj
  have t := δpos j
  have f := failure_pos (boost j) D n
  have l : (n:ℚ)*δ j ≤ ((n:ℚ)+1)^4*(j:ℚ)^2 * δ j := by
    have h : (n:ℚ) ≤ ((n:ℚ)+1)^4 := by
      exact (le_add_of_nonneg_right (by norm_num : (0:ℚ) ≤ 1)).trans
        (by simpa using pow_le_pow_right₀ (show (1:ℚ) ≤ n+1 by simp) (by decide : 1 ≤ 4))
    exact mul_le_mul_of_nonneg_right (h.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ jj))) t.le
  unfold loss21 loss23 toll
  rw [show ∀ a b : ℚ, a+(j*(b+a)+δ j*n) = (j+1:ℚ)*(a+b) + (δ j*n-b) from fun _ _ => by ring]
  rw [mul_comm (δ j),sub_self,add_zero]
  calc
    _ ≤ (2*(j:ℚ)) * ((4*((n:ℚ)+1)*(j:ℚ)^2)*(18*((n:ℚ)+1)^3*δ j) +
        ((n:ℚ)+1)^4*(j:ℚ)^2*δ j) := by
          have z := failure_small d j
          have h : (j:ℚ)+1 ≤ 2*j := by linarith
          gcongr
    _ = 146*((n:ℚ)+1)^4 * (j:ℚ)^3 * δ j := by ring
    _ ≤ _ := by gcongr; norm_num

theorem envelope (n c : ℕ) :
    200*((n:ℚ)+1)^4 * (budget n c:ℚ)^3 * δ (budget n c) ≤ 1/((n:ℚ)+1)^c := by
  let b := bits n c
  have a : (n+1)^(c+4) ≤ 2^b := by
    have h : n+1 ≤ 2^(Nat.log 2 n + 2) :=
      (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    apply (Nat.pow_le_pow_left h _).trans
    rw [← pow_mul,Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have bn : 32 ≤ b := by unfold b bits; nlinarith
  have large : 200*8^3 ≤ 2^b :=
    (show 200*8^3 ≤ 2^32 by decide).trans (Nat.pow_le_pow_right (by decide) bn)
  have bound : 200 * (n+1)^(c+4) * (8*b)^3 ≤ (2:ℕ)^(8*b) := by
    calc
      _ = (200*8^3) * (n+1)^(c+4) * b^3 := by ring
      _ ≤ 2^b * 2^b * (2^b)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul large a) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(b*5) := by rw [pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have z : 200*((n:ℚ)+1)^(c+4)*(8*(b:ℚ))^3 ≤ (2:ℚ)^(8*b) := by exact_mod_cast bound
  unfold δ budget
  rw [one_div_pow]
  unfold b at z
  rw [pow_add] at z
  push_cast
  field_simp
  linarith


theorem cost_small (hd : 0 < D) (hj : Nat.log 2 n+2 ≤ j) :
    cost16 (boost j) D n ≤ 300000*n*D^2*j^3 := by
  have pj : 0 < j := by omega
  have r : rounds (boost j) ≤ (2*j)^2 := by
    apply (rounds_bound _).trans
    apply Nat.pow_le_pow_left
    unfold boost
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pj.ne')
  have u : unitCost (boost j) D ≤ 33000*D*j^2 := by
    unfold unitCost price
    have p : D ≤ D*j^2 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith [Nat.mul_le_mul_right (4096*D) r]
  have d : depth D n+1 ≤ 9*D*j := by
    unfold depth
    nlinarith [Nat.mul_le_mul_left (8*D) hj]
  unfold cost16 work
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le n 1) u) d).trans
    (by nlinarith [show 0 ≤ n*D^2*j^3 by omega])

theorem queries28 (hd : 0 < D) (hj : Nat.log 2 n+2 ≤ j) :
    completion D n + cost16 (boost j) D n ≤ 301000*n*D^2*j^3 := by
  have a : 3*D*(Nat.log 2 n+2) ≤ 3*D*j := Nat.mul_le_mul_left _ hj
  have b : 2+3*D*(Nat.log 2 n+2) ≤ 5*D*j := by nlinarith
  have e : j^2 ≤ j^3 := Nat.pow_le_pow_right (by omega) (by decide)
  apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left n b) a) (cost_small hd hj)).trans
  nlinarith [Nat.mul_le_mul_left (n*D^2) e]

theorem queries21 (hd : 0 < D) (hj : Nat.log 2 n+2 ≤ j) :
    cost21 (boost j) D n (Nat.sqrt n + 1) j ≤ 2500000*(Nat.sqrt n+1)^3*D^4*j^6 := by
  let s := Nat.sqrt n+1
  have nn : n < s*s := Nat.lt_succ_sqrt n
  have sp : 0 < s := Nat.succ_pos _
  have sj : n/s ≤ s := (Nat.div_lt_iff_lt_mul sp).mpr nn |>.le
  have d : D^2 ≤ D^4 := Nat.pow_le_pow_right hd (by decide)
  have jp : 0 < j := by omega
  have t : cellBound n D s ≤ 3*D^2*s := by
    unfold cellBound
    nlinarith [Nat.mul_le_mul_left D (Nat.mul_le_mul_left D sj),
      Nat.le_mul_of_pos_right (D^2) sp]
  have u : cost16 (boost j) D n ≤ 300000*(s*s)*D^4*j^3 :=
    (cost_small hd hj).trans (by gcongr)
  have z := limit_bound sp jp
  unfold cost21 overhead
  change limit s j * (3 * cellBound n D s ^ 2) + limit s j * cost16 (boost j) D n +
    j*(limit s j * cost16 (boost j) D n) ≤ 2500000*s^3*D^4*j^6
  calc
    _ ≤ 4*s*j^2 * (3*(3*D^2*s)^2) +
        4*s*j^2*(300000*(s*s)*D^4*j^3) + j*(4*s*j^2*(300000*(s*s)*D^4*j^3)) := by gcongr
    _ = s^3*D^4*(108*j^2+1200000*j^5+1200000*j^6) := by ring
    _ ≤ s^3*D^4*(2500000*j^6) := by
      apply Nat.mul_le_mul_left
      have := Nat.pow_le_pow_right jp (by decide : 2 ≤ 6)
      have := Nat.pow_le_pow_right jp (by decide : 5 ≤ 6)
      omega
    _ = _ := by ring

theorem high21 (d : D ≤ n+1) (c : ℕ) :
    loss21 (boost (budget n c)) D n (Nat.sqrt n + 1) (budget n c) ≤ 1/((n:ℚ)+1)^c :=
  (error_envelope d (by have := budget_large n c; omega)).trans (envelope n c)

theorem high28 (d : D ≤ n+1) (c : ℕ) :
    failure (boost (budget n c)) D n ≤ 1/((n:ℚ)+1)^c := by
  apply le_trans (failure_small d _) (le_trans _ (envelope n c))
  have h : (1:ℚ) ≤ (budget n c:ℚ) := by
    exact_mod_cast (show 1 ≤ budget n c by have := budget_large n c; omega)
  have := δpos (budget n c)
  apply mul_le_mul_of_nonneg_right _ this.le
  have a : 18*((n:ℚ)+1)^3 ≤ 200*((n:ℚ)+1)^4 := by
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by simp) (by decide)) (by positivity) (by norm_num)
  exact a.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))

/-- Normalized finite statement for Theorem 21. -/
theorem bounded (V : Type) [Fintype V] (hd : 0 < D) (d : D ≤ Fintype.card V + 1) (c : ℕ) :
    let n := Fintype.card V
    Solves (Model D : SimpleGraph V → Prop) (fun G H => H = G)
      (2500000*(Nat.sqrt n+1)^3*D^4*(budget n c)^6) (1/((n:ℚ)+1)^c) :=
  (theorem21 V hd _ _).weaken (queries21 hd (budget_large _ c)) (high21 d c)

/-- Normalized finite statement for Theorem 28. -/
theorem unique_paths (V : Type) [Fintype V] (hd : 0 < D) (d : D ≤ Fintype.card V + 1) (c : ℕ) :
    let n := Fintype.card V
    Solves (fun G : SimpleGraph V => G.Connected ∧ Bound G D ∧ Geodetic G)
      (fun G f => f = G.Adj)
      (301000*n*D^2*(budget n c)^3) (1/((n:ℚ)+1)^c) :=
  (theorem28 V hd _).weaken (queries28 hd (budget_large _ c)) (high28 d c)

end
end Oracle
