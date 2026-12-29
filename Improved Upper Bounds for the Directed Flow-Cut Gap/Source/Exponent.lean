import Source.Scale
noncomputable section
namespace Directed.Source
open Maker Adaptive
def H (n : ℕ) := Adaptive.overhead (epochs n) (rounds n) (logTwo n)

theorem expand {m D : ℕ} {ρ : ℝ} (hm : 0 < m) (hd : D ≤ 2^m)
    (hp : 0 ≤ ρ) (hρ : ρ ≤ (D:ℝ)) :
    0 ≤ Adaptive.overhead m D ρ ∧ Adaptive.overhead m D ρ ≤ 2^(50*m) := by
  let q := (2:ℝ)^m
  have hq : 2 ≤ q := le_self_pow₀ (by norm_num) hm.ne'
  have ho : 1 ≤ q := by linarith
  have hpos : 0 < q := by linarith
  have hm' : (m:ℝ)+1 ≤ q := by unfold q; exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
  have hd' : (D:ℝ) ≤ q := by unfold q; exact_mod_cast hd
  have he : (4:ℝ)^m = q^2 := by
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
  unfold Adaptive.overhead extra bank
  constructor
  · positivity
  rw [he,Nat.mul_comm 50,pow_mul]
  calc
    _ ≤ (1+(3+2*q*(q^2+2*(96*q^2*(q+1)*q)*((3*q+1)*(2*q+1)))))*(32*q^2)^3 := by
      have h := hρ.trans hd'
      gcongr
    _ ≤ 2^31*q^13 := by
      have e (i : ℕ) (hi : i ≤ 13) : q^i ≤ q^13 := pow_le_pow_right₀ ho hi
      linarith [e 6 (by decide),e 9 (by decide),e 10 (by decide),e 11 (by decide),
        e 12 (by decide),show 0 ≤ q^13 by positivity]
    _ ≤ q^31*q^13 := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ ho (by decide)

theorem subpower {n k : ℕ} (h : 2^(2^(4+400*k)) ≤ n) :
    0 ≤ H n ∧ H n ^ k ≤ n := by
  obtain ⟨hn,u⟩ := large h
  obtain ⟨m,d,_,y⟩ := scale hn (by omega)
  obtain ⟨a,b⟩ := expand m d (log_pos hn).le (log_range (by omega : 0<n)).2
  have z : 50*epochs n*k ≤ n.log2 := by nlinarith [Nat.mul_le_mul_right (epochs n) u]
  refine ⟨a,(pow_le_pow_left₀ a b k).trans ?_⟩
  rw [← pow_mul]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) z).trans (Nat.log2_self_le (by omega))
end Directed.Source
