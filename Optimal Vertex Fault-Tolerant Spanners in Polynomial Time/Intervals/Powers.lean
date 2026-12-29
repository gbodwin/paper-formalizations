import Intervals.Weights
import Mathlib.Data.Nat.Sqrt

noncomputable section
namespace PolynomialVFT.Interval
open Finset Real
open ArithmeticFunction hiding log

theorem one_base (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    (∑ d ∈ Ioc 0 n, if d ∣ p^(Nat.log p n) then Λ d else 0) ≤ log n := by
  rw [← sum_filter]
  calc
    _ ≤ ∑ d ∈ (p^Nat.log p n).divisors, Λ d := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by positivity⟩
    _ ≤ _ := by
      rw [vonMangoldt_sum]
      exact log_le_log (by positivity) (Nat.cast_le.mpr (Nat.pow_log_le_self p hn.ne'))

theorem powers {m n : ℕ} (hm : m ≤ n) (hn : 0 < n)
    (h : ∀ p, m < p → p ≤ n → ¬Nat.Prime p) :
    P n ≤ P m + n.sqrt * log n := by
  have he : P m = ∑ d ∈ Ioc 0 n, if d ≤ m then Λ d else 0 := by
    rw [← sum_filter]
    unfold P
    apply sum_congr _ (by intros; rfl)
    ext d
    simp only [mem_filter,mem_Ioc]
    omega
  let W (d p : ℕ) : ℝ := if d ∣ p^Nat.log p n then Λ d else 0
  have hw (d p : ℕ) : 0 ≤ W d p := by
    unfold W
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  have ht : (∑ d ∈ Ioc 0 n, ∑ p ∈ Ioc 0 n.sqrt, W d p) ≤ n.sqrt * log n := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _p ∈ Ioc 0 n.sqrt, log n :=
        sum_le_sum fun p hp => one_base n p hn (mem_Ioc.mp hp).1
      _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  refine le_trans ?_ (add_le_add_right ht (P m))
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hw' := sum_nonneg (s:=Ioc 0 n.sqrt) (fun p _ => hw d p)
  split
  · exact le_add_of_nonneg_right hw'
  · rename_i hx
    rw [zero_add]
    by_cases hz : Λ d = 0
    · exact hz.le.trans hw'
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp (vonMangoldt_ne_zero_iff.mp hz)
    have hd' := (mem_Ioc.mp hd).2
    have hk' : 2 ≤ k := by
      by_contra! hh
      have : k = 1 := by omega
      subst k
      rw [pow_one] at hx hd'
      exact h p (by omega) hd' hp
    have hl : p ≤ n.sqrt := Nat.le_sqrt.mpr (by
      rw [← pow_two]
      exact (Nat.pow_le_pow_right hp.pos hk').trans hd')
    have hv := Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hd')
    have hs := single_le_sum (fun i _ => hw (p^k) i) (mem_Ioc.mpr ⟨hp.pos,hl⟩)
    exact le_trans (by simp [W,hv]) hs

end PolynomialVFT.Interval
