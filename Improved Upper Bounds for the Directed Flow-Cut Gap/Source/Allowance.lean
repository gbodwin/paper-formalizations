import Source.Seventeen
import Weak.Epochs
noncomputable section
namespace Directed.Source
open Maker Witness Adaptive
open scoped Classical

def ceiling (n : ℕ) := (4:ℝ)^(epochs n+1)
def loss (n : ℕ) := multiplier n (ceiling n) (logTwo n)
theorem prices {n : ℕ} (hn : 2 ≤ n) (hd : 4 ≤ digit n) :
    1 ≤ ceiling n ∧ 32*ceiling n ≤ loss n ∧ loss n ≤ 2^(62*epochs n) := by
  obtain ⟨p,u,_⟩ := scale hn hd
  let q := (2:ℝ)^epochs n
  have z : 2 ≤ q := le_self_pow₀ (by norm_num) p.ne'
  have one : 1 ≤ q := by linarith
  have pos : 0 < q := by linarith
  have d : (rounds n:ℝ) ≤ q := by unfold q; exact_mod_cast u
  have l : 1 ≤ logTwo n := by
    apply le_trans _ (log_range (show 0<n by omega)).1
    exact_mod_cast (Nat.le_log2 (show n≠0 by omega)).mpr (show 2^1 ≤ n from hn)
  have r := (log_range (by omega : 0<n)).2.trans d
  have a : 1 ≤ ceiling n := one_le_pow₀ (by norm_num)
  have ap : 0 < ceiling n := by linarith
  have c : ceiling n ≤ q^4 := by
    unfold ceiling q
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num) (by omega)
  have b : (128:ℝ)*ceiling n ≤ q^11 := calc
    _ ≤ q^7*q^4 := by
      have g : (128:ℝ) ≤ q^7 := (by norm_num : (128:ℝ) ≤ 2^7).trans (by gcongr)
      gcongr
    _ = _ := by ring
  unfold loss multiplier
  refine ⟨a,?_,?_⟩
  · have v : (1:ℝ) ≤ (128*ceiling n)^4 := one_le_pow₀ (by linarith)
    calc
      _ = 32*1*ceiling n*1*1 := by ring
      _ ≤ _ := by gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) (rounds n)]
  have x : (2048:ℝ) ≤ q^11 := (by norm_num : (2048:ℝ) ≤ 2^11).trans (by gcongr)
  have y : (rounds n:ℝ)+2 ≤ q^2 := by nlinarith
  calc
    _ ≤ q^11*q*q^4*(q^11)^4*q^2 := by gcongr
    _ = q^62 := by ring
    _ = _ := by rw [Nat.mul_comm 62,pow_mul]

theorem small (k : ℕ) : ∃ N, ∀ n ≥ N, 4 ≤ n ∧ 4 ≤ digit n ∧
    1 ≤ ceiling n ∧ 32*ceiling n ≤ loss n ∧ loss n ^ k ≤ n := by
  refine ⟨2^(2^(4+400*(2*k))),fun n h => ?_⟩
  obtain ⟨hn,d⟩ := large h
  have hn' : 4 ≤ n := (show 2^2 ≤ n by
    apply le_trans _ h
    exact Nat.pow_le_pow_right (by decide) (by
      exact (Nat.le_self_pow (by omega : 4+400*(2*k)≠0) 2)))
  have u := (scale hn (by omega)).2.2.2
  obtain ⟨a,b,c⟩ := prices hn (by omega)
  have z : 62*epochs n*k ≤ n.log2 := by nlinarith [Nat.mul_le_mul_right (epochs n) d]
  refine ⟨hn',by omega,a,b,(pow_le_pow_left₀ (by linarith) c k).trans ?_⟩
  rw [← pow_mul]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) z).trans (Nat.log2_self_le (by omega))

theorem next_factor {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop}
    [DecidableRel G] {k : ℕ} {L : ℝ} {U : Finset V} (hn : 4 ≤ Fintype.card V) (hl : 1 ≤ L)
    (p : Direct.History G (logTwo (Fintype.card V)) (P0 G L) Finset.univ (w0 L) (1/L) k U) :
    (4:ℝ)^k/L ≤ ceiling (Fintype.card V)/L := by
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact pow_le_pow_right₀ (by norm_num) (Direct.lemma13 hn hl p)
end Directed.Source
