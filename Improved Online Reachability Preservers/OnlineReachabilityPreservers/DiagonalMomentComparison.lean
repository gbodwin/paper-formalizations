import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.Bertrand
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.OrderedLatticeAsymptoticGap
import OnlineReachabilityPreservers.PrimeMomentFullRows

/-! Compare the literal half maximum and a regular full witness at equal budgets. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem diagonal_singletons (n cutoff : ℕ) :
    let rows := fun i : Fin n => [i]
    Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
      BridgeFree (Before rows) cutoff ∧ (∑ i, (rows i).length) = n := by
  refine ⟨fun _ _ same => by simpa using same, fun i => by simp, ?_, by simp⟩
  intro d _
  exact ⟨fun b => by
    have step := b.riverStep
    have first : b.vertex 0 = b.river := by simpa using step.1
    have last : b.vertex (Fin.last (d+1)) = b.river := by simpa using step.2.1
    exact listBefore_ne step (first.trans last.symm)⟩

private theorem diagonal_singletons_caps {n : ℕ} (positive : 0<n) :
    listOutputAverageCaps (fun i : Fin n => [i]) := by
  have degree (v : Fin n) : occurrences (fun i : Fin n => ([i] : List (Fin n)).toFinset) v = {v} := by
    ext i
    simp [mem_occurrences, eq_comm]
  have realPos : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  simp only [listOutputAverageCaps, Fintype.card_fin, degree, card_singleton,
    Nat.cast_one, List.length_singleton]
  norm_num [realPos]

private theorem diagonal_prime_between_powers {k n : ℕ} (positive : 0<k) (large : 2^k≤n) :
    ∃ q : ℕ, Nat.Prime q ∧ q^k≤n ∧ n≤(2*q)^k := by
  let s := Nat.nthRoot k n
  have sLarge : 2≤s := (Nat.le_nthRoot_iff positive.ne').mpr large
  obtain ⟨q,prime,lower,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (s/2) (by omega)
  refine ⟨q,prime,(Nat.le_nthRoot_iff positive.ne').mp (show q≤s by omega), ?_⟩
  exact (Nat.lt_pow_nthRoot_add_one positive.ne' n).le.trans (Nat.pow_le_pow_left (show s+1≤2*q by omega) _)

private theorem diagonal_rpow_split {n k : ℕ} (hn : 0<n) :
    (n:ℝ)^(13/10:ℝ) = (n:ℝ)^(3/10-1/(k:ℝ))*(n:ℝ)^(1+1/(k:ℝ)) := by
  rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]
  congr 1
  ring

private theorem diagonal_scale_rpow {k n a : ℕ} (positive : 0<k) (fit : n≤a^k) :
    (n:ℝ)^(1+1/(k:ℝ))≤(a:ℝ)^(k+1) := by
  have kPos : 0<(k:ℝ) := Nat.cast_pos.mpr positive
  have power : (n:ℝ)≤(a:ℝ)^k := by exact_mod_cast fit
  calc
    _ ≤ ((a:ℝ)^k)^(1+1/(k:ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) power (by positivity)
    _ = (a:ℝ)^(k+1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
      have exponent : (k:ℝ)*(1+1/(k:ℝ)) = ((k+1:ℕ):ℝ) := by
        push_cast
        field_simp
      rw [exponent, Real.rpow_natCast]

/-- For every cutoff at least four and equal positive budgets, a
regular literal full witness fits both budgets and has mass at least
the literal half maximum divided by `C * n^(3/10 - 1/k)`. Its mass
is at most the half maximum and its four caps use its own averages. -/
theorem localOrderDistinctExtremal_full_diagonal_moment_comparison (k : ℕ) (four : 4≤k) :
    ∃ C≥(1:ℝ), ∀ n : ℕ, 0<n →
      ∃ half : Fin n → List (Fin n), Function.Injective half ∧
        (∀ i, half i≠[] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) k ∧
        (∀ other : Fin n → List (Fin n), Function.Injective other →
          (∀ i, other i≠[] ∧ (other i).Nodup) → HalfBridgeFree (Before other) k →
          (∑ i, (other i).length)≤∑ i, (half i).length) ∧
        ∃ m≤n, ∃ full : Fin m → List (Fin m), Function.Injective full ∧
          (∀ i, full i≠[] ∧ (full i).Nodup) ∧ BridgeFree (Before full) k ∧
          listOutputAverageCaps full ∧ (∑ i, (full i).length)≤∑ i, (half i).length ∧
          (∑ i, ((half i).length:ℝ))≤
            C*(n:ℝ)^(3/10-1/(k:ℝ))*(∑ i, ((full i).length:ℝ)) := by
  obtain ⟨K,Kone,upper⟩ := theorem38_list_diagonal_upper
  have kPos : 0<k := by omega
  have const : (1:ℝ)≤(2:ℝ)^(k+1) := one_le_pow₀ (by norm_num)
  refine ⟨K*2^(k+1),Kone.trans (le_mul_of_one_le_right (zero_le_one.trans Kone) const),?_⟩
  intro n hn
  let single (i : Fin n) := [i]
  obtain ⟨oneToOne,simple,free,singleMass⟩ := diagonal_singletons n k
  obtain ⟨half,distinct,valid,halfFree,best,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) true hn ⟨single,oneToOne,simple,free.halfFree⟩
  refine ⟨half,distinct,valid,halfFree,best,?_⟩
  have bound := upper (m := n) (by omega) le_rfl le_rfl half (fun i => (valid i).2)
    (fun d h => halfFree (h.trans four))
  rw [diagonal_rpow_split (k := k) hn] at bound
  have transfer (mass : ℝ) (scale : (n:ℝ)^(1+1/(k:ℝ))≤2^(k+1)*mass) :
      (∑ i, ((half i).length:ℝ)) ≤ K*2^(k+1)*(n:ℝ)^(3/10-1/(k:ℝ))*mass := calc
    _ ≤ K*((n:ℝ)^(3/10-1/(k:ℝ))*(n:ℝ)^(1+1/(k:ℝ))) := bound
    _ ≤ K*((n:ℝ)^(3/10-1/(k:ℝ))*(2^(k+1)*mass)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scale (by positivity)) (zero_le_one.trans Kone)
    _ = _ := by ring
  by_cases large : (2:ℕ)^k≤n
  · obtain ⟨q,prime,fits,near⟩ := diagonal_prime_between_powers kPos large
    let : Fact (Nat.Prime q) := ⟨prime⟩
    obtain ⟨full,injective,lengths,admissible,mass,_,caps⟩ := prime_moment_full_rows q k (by omega)
    have present (i : Fin (q^k)) : full i≠[] ∧ (full i).Nodup := ⟨(lengths i).1,(lengths i).2.1⟩
    have fullFree := admissible k (min_le_left _ _)
    have count : q^k+(n-q^k)=n := Nat.add_sub_of_le fits
    obtain ⟨singleDistinct,singleValid,singleFree,extraMass⟩ := diagonal_singletons (n-q^k) k
    obtain ⟨padded,paddedDistinct,paddedValid,paddedFree,paddedMass⟩ :=
      exists_literal_full_disjoint_union full (fun i : Fin (n-q^k) => [i])
        injective singleDistinct present singleValid fullFree singleFree
    have paddedLimit : (∑ i, (padded i).length)≤∑ i, (half i).length := by
      revert padded paddedDistinct paddedValid paddedFree
      rw [count]
      intro padded paddedDistinct paddedValid paddedFree _
      exact best padded paddedDistinct paddedValid paddedFree.halfFree
    refine ⟨q^k,fits,full,injective,present,fullFree,caps,by omega,?_⟩
    apply transfer
    rw [← Nat.cast_sum, mass, Nat.cast_pow]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_pow] using diagonal_scale_rpow kPos near
  · refine ⟨n,le_rfl,single,oneToOne,simple,free,diagonal_singletons_caps hn,?_,?_⟩
    · exact (show (∑ i, (single i).length)=n from singleMass).trans_le dense
    · apply transfer
      rw [← Nat.cast_sum, show (∑ i, (single i).length)=n from singleMass]
      have scale : (n:ℝ)^(1/(k:ℝ))≤2 := calc
        _ ≤ (((2:ℝ)^k))^(1/(k:ℝ)) := by
          apply Real.rpow_le_rpow (Nat.cast_nonneg n) _ (by positivity)
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge large))
        _ = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
          have exponent : (k:ℝ)*(1/(k:ℝ))=1 := by field_simp
          rw [exponent, Real.rpow_one]
      rw [Real.rpow_add (Nat.cast_pos.mpr hn),Real.rpow_one,mul_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_right (scale.trans (by
        simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤k+1 by omega))))
        (Nat.cast_nonneg n)

end OnlineReachabilityPreservers
