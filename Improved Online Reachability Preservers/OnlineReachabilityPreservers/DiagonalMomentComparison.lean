import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.HermitianThreeRows
import OnlineReachabilityPreservers.OrderedLatticeAsymptoticGap
import OnlineReachabilityPreservers.PrimeMomentFullRows
import OnlineReachabilityPreservers.QuadraticBudgetFrozenFullThree

/-! Compare the literal half maximum and regular full witnesses at comparable and power-related budgets. -/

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

private theorem literal_full_extend_with_reserve {mV mP n p k : ℕ}
    (rows : Fin mP → List (Fin mV)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i≠[] ∧ (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (fitsV : mV≤n) (fitsP : mP≤p) (reserve : p≤(n-mV)^2/4) :
    ∃ padded : Fin p → List (Fin n), Function.Injective padded ∧
      (∀ i, padded i≠[] ∧ (padded i).Nodup) ∧ BridgeFree (Before padded) k ∧
      (∑ i, (rows i).length)≤∑ i, (padded i).length := by
  let v := n-mV
  let r := p-mP
  have capacity : r≤v+max (2*(v-1)) (v^2/4) :=
    le_trans (Nat.sub_le _ _) (reserve.trans
      ((le_max_right _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨spare,spareDistinct,spareValid,spareFree⟩ := literal_full_all_feasible_iff.mpr capacity
  obtain ⟨padded,unique,well,allowed,total⟩ :=
    exists_literal_full_disjoint_union rows spare distinct spareDistinct valid spareValid
      free (fun d _ => spareFree d)
  have witness : ∃ padded : Fin (mP+r) → List (Fin (mV+v)), Function.Injective padded ∧
      (∀ i, padded i≠[] ∧ (padded i).Nodup) ∧ BridgeFree (Before padded) k ∧
      (∑ i, (rows i).length)≤∑ i, (padded i).length :=
    ⟨padded,unique,well,allowed,total ▸ Nat.le_add_right _ _⟩
  have vertices : mV+v=n := Nat.add_sub_of_le fitsV
  have labels : mP+r=p := Nat.add_sub_of_le fitsP
  exact vertices ▸ labels ▸ witness

/-- At a fixed budget ratio, the same exponent controls the literal
half maximum by a regular finite-cutoff full witness. This exact-count
comparison covers all positive feasible budgets in the ratio range. -/
theorem localOrderDistinctExtremal_full_comparable_moment_comparison
    (A k : ℕ) (positiveRatio : 0<A) (four : 4≤k) :
    ∃ C≥(1:ℝ), ∀ {n p : ℕ}, 0<n → 0<p → max n p≤A*min n p →
      (∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
        (∀ i, paths i≠[] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) k) →
      ∃ half : Fin p → List (Fin n), Function.Injective half ∧
        (∀ i, half i≠[] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) k ∧
        (∀ other : Fin p → List (Fin n), Function.Injective other →
          (∀ i, other i≠[] ∧ (other i).Nodup) → HalfBridgeFree (Before other) k →
          (∑ i, (other i).length)≤∑ i, (half i).length) ∧
        ∃ m≤min n p, ∃ full : Fin m → List (Fin m), Function.Injective full ∧
          (∀ i, full i≠[] ∧ (full i).Nodup) ∧ BridgeFree (Before full) k ∧
          listOutputAverageCaps full ∧ (∑ i, (full i).length)≤∑ i, (half i).length ∧
          (∑ i, ((half i).length:ℝ))≤
            C*((max n p : ℕ):ℝ)^(3/10-1/(k:ℝ))*(∑ i, ((full i).length:ℝ)) := by
  obtain ⟨K,Kone,upper⟩ := theorem38_list_diagonal_upper
  let N := max (2^(k+1)) (16*A)
  let D : ℝ := K*(6*(A:ℝ))^(k+1)
  let E : ℝ := ((A*N : ℕ):ℝ)^2
  have Dlarge : 1≤D := Kone.trans (le_mul_of_one_le_right (zero_le_one.trans Kone)
    (one_le_pow₀ (by exact_mod_cast (show 1≤6*A by omega))))
  have Epos : 0≤E := sq_nonneg _
  refine ⟨D+E,by linarith only [Dlarge,Epos],?_⟩
  intro n p hn hp ratio eligible
  let a := max n p
  let b := min n p
  have aPos : 0<a := hn.trans_le (le_max_left _ _)
  have bPos : 0<b := lt_min hn hp
  have kPos : 0<k := by omega
  have nBound : n≤A*b := (le_max_left _ _).trans ratio
  have pBound : p≤A*b := (le_max_right _ _).trans ratio
  obtain ⟨half,distinct,valid,halfFree,best,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) true hp eligible
  refine ⟨half,distinct,valid,halfFree,best,?_⟩
  let exponent := (3/10:ℝ)-1/(k:ℝ)
  by_cases enough : N≤b
  · have size : 2^(k+1)≤b := (le_max_left _ _).trans enough
    have rootBudget : 2^k≤b/2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [pow_succ] using size)
    obtain ⟨q,prime,fits,cover⟩ := diagonal_prime_between_powers kPos rootBudget
    let : Fact (Nat.Prime q) := ⟨prime⟩
    let m := q^k
    have twice : 2*m≤b := by
      have pay := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp fits
      simpa only [m,Nat.mul_comm] using pay
    have smallV : m≤n := (le_trans (by omega : m≤b) (min_le_left _ _))
    have smallP : m≤p := (le_trans (by omega : m≤b) (min_le_right _ _))
    have small : m≤b := by omega
    let u := n-m
    have enoughV : 16*A≤n := ((le_max_right _ _).trans enough).trans (min_le_left _ _)
    have halfV : n≤2*u := by have atMost := twice.trans (min_le_left n p); dsimp [u]; omega
    have largeU : 8*A≤u := by omega
    have square : 4*p≤u^2 := calc
      _ ≤ 4*(A*b) := Nat.mul_le_mul_left _ pBound
      _ = (4*A)*b := by ring
      _ ≤ (4*A)*n := Nat.mul_le_mul_left _ (min_le_left _ _)
      _ ≤ (4*A)*(2*u) := Nat.mul_le_mul_left _ halfV
      _ = (8*A)*u := by ring
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ largeU
    have reserve : p≤u^2/4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm] using square)
    obtain ⟨full,injective,lengths,admissible,mass,_,caps⟩ := prime_moment_full_rows q k (by omega)
    have present (i : Fin m) : full i≠[] ∧ (full i).Nodup := ⟨(lengths i).1,(lengths i).2.1⟩
    have fullFree := admissible k (min_le_left _ _)
    obtain ⟨padded,paddedDistinct,paddedValid,paddedFree,paddedMass⟩ :=
      literal_full_extend_with_reserve full injective present fullFree smallV smallP reserve
    refine ⟨m,small,full,injective,present,fullFree,caps,
      paddedMass.trans (best padded paddedDistinct paddedValid paddedFree.halfFree),?_⟩
    have nonzeroPower : 1≤(2*q)^k := Nat.one_le_pow _ _ (by have := prime.two_le; omega)
    have bPower : b≤3*(2*q)^k := by omega
    have aPower : a≤(6*A*q)^k := calc
      _ ≤ A*b := ratio
      _ ≤ A*(3*(2*q)^k) := Nat.mul_le_mul_left _ bPower
      _ = (3*A)*(2*q)^k := by ring
      _ ≤ (3*A)^k*(2*q)^k := Nat.mul_le_mul_right _ (Nat.le_self_pow kPos.ne' _)
      _ = _ := by rw [← mul_pow]; congr 1; ring
    have scaled : (a:ℝ)^(1+1/(k:ℝ))≤(6*(A:ℝ))^(k+1)*(q:ℝ)^(k+1) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_pow] using diagonal_scale_rpow kPos aPower
    have bound := upper (m := a) aPos (le_max_left _ _) (le_max_right _ _) half (fun i => (valid i).2)
      (fun d h => halfFree (h.trans four))
    rw [diagonal_rpow_split (k := k) aPos] at bound
    have realMass : (∑ i, ((full i).length:ℝ))=(q:ℝ)^(k+1) := by exact_mod_cast mass
    rw [realMass]
    calc
      _ ≤ K*((a:ℝ)^exponent*(a:ℝ)^(1+1/(k:ℝ))) := bound
      _ ≤ K*((a:ℝ)^exponent*((6*(A:ℝ))^(k+1)*(q:ℝ)^(k+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scaled (by positivity)) (zero_le_one.trans Kone)
      _ = D*(a:ℝ)^exponent*(q:ℝ)^(k+1) := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [Epos])
        (by positivity)) (by positivity)
  · obtain ⟨singletonDistinct,singletonValid,singletonFree,singletonMass⟩ := diagonal_singletons 1 k
    have atMost : A*b≤A*N := Nat.mul_le_mul_left _ (le_of_not_ge enough)
    have len (i) : (half i).length≤n := by
      simpa only [Fintype.card_fin,List.toFinset_card_of_nodup (valid i).2] using
        Finset.card_le_univ (half i).toFinset
    have mass : (∑ i, (half i).length)≤(A*N)^2 := calc
      _ ≤ ∑ _ : Fin p, n := sum_le_sum (fun i _ => len i)
      _ = p*n := by simp
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (pBound.trans atMost) (nBound.trans atMost)
    have massReal : (∑ i, ((half i).length:ℝ))≤E := by dsimp only [E]; exact_mod_cast mass
    have expPos : 0≤exponent := by
      have kFour : (4:ℝ)≤k := by exact_mod_cast four
      have kR : 0<(k:ℝ) := Nat.cast_pos.mpr kPos
      have fraction : (1:ℝ)/(k:ℝ)≤1/4 := (div_le_iff₀ kR).mpr (by linarith only [kFour])
      dsimp [exponent]
      linarith only [fraction]
    have factor : 1≤(a:ℝ)^exponent := Real.one_le_rpow (by exact_mod_cast aPos) expPos
    refine ⟨1,bPos,(fun i => [i]),singletonDistinct,singletonValid,singletonFree,
      diagonal_singletons_caps (by decide),singletonMass.trans_le (hn.trans_le dense),?_⟩
    have realMass : (∑ i : Fin 1, (([i] : List (Fin 1)).length:ℝ))=1 := by simp
    rw [realMass, mul_one]
    exact massReal.trans ((by linarith only [Dlarge] : E≤D+E).trans
      (le_mul_of_one_le_right (by linarith only [Dlarge,Epos]) factor))

/-- A balanced regular full-free block with a sixth-root width. -/
theorem packed_diagonal_regular_witness {b : ℕ} (large : 256 ≤ b) :
    ∃ w m, 2 ≤ w ∧ 2*m ≤ b ∧ b ≤ (4*w)^6 ∧
      ∃ rows : Fin m → List (Fin m), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧
        (∀ d, IsEmpty (Bridge (Before rows) d)) ∧
        listOutputAverageCaps rows ∧ w^7 ≤ ∑ i, (rows i).length := by
  let w := Nat.nthRoot 6 (b/4)
  have quad : 2^6 ≤ b/4 := (Nat.le_div_iff_mul_le (by decide)).mpr large
  have wide : 2 ≤ w := (Nat.le_nthRoot_iff (by decide)).mpr quad
  have fits : w^6 ≤ b/4 := (Nat.le_nthRoot_iff (by decide)).mp le_rfl
  have near : b/4 < (w+1)^6 := Nat.lt_pow_nthRoot_add_one (by decide) (b/4)
  let q := w*(w+(w*w+1)*w^2)+1
  have eq : q = w^5+w^3+w^2+1 := by dsimp [q]; ring
  have lower : w^5 ≤ q := by rw [eq]; omega
  have upper : q ≤ 2*w^5 := by
    have first : w^2+1 ≤ w^3 := calc
      _ ≤ 2*w^2 := by
        have one : 1 ≤ w^2 := Nat.pow_pos (by omega)
        omega
      _ ≤ w*w^2 := Nat.mul_le_mul_right _ wide
      _ = _ := by ring
    have twice : 2*w^3 ≤ w^5 := calc
      _ ≤ w^2*w^3 := Nat.mul_le_mul_right _ (by
        have four := Nat.pow_le_pow_left wide 2
        omega)
      _ = _ := by ring
    rw [eq]
    omega
  have nFit : 2*(w*q) ≤ b := calc
    _ ≤ 2*(w*(2*w^5)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper)
    _ = w^6*4 := by ring
    _ ≤ b := (Nat.le_div_iff_mul_le (by decide)).mp fits
  have bCover : b ≤ (4*w)^6 := calc
    _ ≤ 4*(w+1)^6 := by omega
    _ ≤ 4*(2*w)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4*2^6)*w^6 := by ring
    _ ≤ 4^6*w^6 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  obtain ⟨rows,distinct,valid,free,mass,_,caps⟩ :=
    packed_quadratic_rows_all_free q (layers := w) (slopes := w) wide (Nat.lt_succ_self _)
  refine ⟨w,w*q,wide,nFit,bCover,rows,distinct,fun i => ⟨(valid i).1,(valid i).2.1⟩,free,caps,?_⟩
  rw [mass]
  calc
    _ = w*(w*w^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lower)

/-- For any half cutoff of at least four and any fixed budget ratio,
a simple literal full witness excluding every bridge size is within
a factor (C\max(n,p)^{2/15}) of the attained half maximum. The
constant depends only on the budget ratio. -/
theorem localOrderDistinctExtremal_full_comparable_packed_comparison
    (A : ℕ) (positiveRatio : 0 < A) :
    ∃ C ≥ (1:ℝ), ∀ {n p k : ℕ}, 4 ≤ k → 0 < n → 0 < p → max n p ≤ A*min n p →
      (∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k) →
      ∃ half : Fin p → List (Fin n), Function.Injective half ∧
        (∀ i, half i ≠ [] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) k ∧
        (∀ other : Fin p → List (Fin n), Function.Injective other →
          (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) k →
          (∑ i, (other i).length) ≤ ∑ i, (half i).length) ∧
        ∃ m ≤ min n p, ∃ full : Fin m → List (Fin m), Function.Injective full ∧
          (∀ i, full i ≠ [] ∧ (full i).Nodup) ∧ (∀ d, IsEmpty (Bridge (Before full) d)) ∧
          listOutputAverageCaps full ∧ (∑ i, (full i).length) ≤ ∑ i, (half i).length ∧
          (∑ i, ((half i).length:ℝ)) ≤
            C*((max n p : ℕ):ℝ)^(2/15:ℝ)*(∑ i, ((full i).length:ℝ)) := by
  obtain ⟨K,Kone,upper⟩ := theorem38_list_diagonal_upper
  let N := max 256 (16*A)
  let D : ℝ := K*(4*(A:ℝ))^7
  let E : ℝ := ((A*N:ℕ):ℝ)^2
  have Dlarge : 1 ≤ D := Kone.trans
    (le_mul_of_one_le_right (zero_le_one.trans Kone)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4*A by omega))))
  have Epos : 0 ≤ E := sq_nonneg _
  refine ⟨D+E,by linarith only [Dlarge,Epos],?_⟩
  intro n p k four hn hp ratio eligible
  let a := max n p
  let b := min n p
  have aPos : 0 < a := hn.trans_le (le_max_left _ _)
  have bPos : 0 < b := lt_min hn hp
  have nBound : n ≤ A*b := (le_max_left _ _).trans ratio
  have pBound : p ≤ A*b := (le_max_right _ _).trans ratio
  obtain ⟨half,distinct,valid,halfFree,best,dense,_⟩ :=
    localOrderDistinctExtremal_isDense (k := k) true hp eligible
  refine ⟨half,distinct,valid,halfFree,best,?_⟩
  by_cases enough : N ≤ b
  · have size : 256 ≤ b := (le_max_left _ _).trans enough
    obtain ⟨w,m,_,twice,bCover,full,unique,present,allFree,caps,mass⟩ :=
      packed_diagonal_regular_witness size
    have small : m ≤ b := by omega
    have smallV : m ≤ n := small.trans (min_le_left _ _)
    have smallP : m ≤ p := small.trans (min_le_right _ _)
    let u := n-m
    have enoughV : 16*A ≤ n := ((le_max_right _ _).trans enough).trans (min_le_left _ _)
    have halfV : n ≤ 2*u := by have atMost := twice.trans (min_le_left n p); dsimp [u]; omega
    have largeU : 8*A ≤ u := by omega
    have square : 4*p ≤ u^2 := calc
      _ ≤ 4*(A*b) := Nat.mul_le_mul_left _ pBound
      _ = (4*A)*b := by ring
      _ ≤ (4*A)*n := Nat.mul_le_mul_left _ (min_le_left _ _)
      _ ≤ (4*A)*(2*u) := Nat.mul_le_mul_left _ halfV
      _ = (8*A)*u := by ring
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ largeU
    have reserve : p ≤ u^2/4 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm] using square)
    obtain ⟨padded,paddedDistinct,paddedValid,paddedFree,paddedMass⟩ :=
      literal_full_extend_with_reserve full unique present (k := k) (fun d _ => allFree d)
        smallV smallP reserve
    refine ⟨m,small,full,unique,present,allFree,caps,
      paddedMass.trans (best padded paddedDistinct paddedValid paddedFree.halfFree),?_⟩
    have aPower : a ≤ (4*A*w)^6 := calc
      _ ≤ A*b := ratio
      _ ≤ A*(4*w)^6 := Nat.mul_le_mul_left _ bCover
      _ ≤ A^6*(4*w)^6 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = _ := by rw [← mul_pow]; congr 1; ring
    have scaled : (a:ℝ)^(1+1/(6:ℝ)) ≤ (4*(A:ℝ))^7*(w:ℝ)^7 := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_pow] using
        diagonal_scale_rpow (k := 6) (by decide) aPower
    have bound := upper (m := a) aPos (le_max_left _ _) (le_max_right _ _) half (fun i => (valid i).2)
      (fun d h => halfFree (h.trans four))
    have split : (a:ℝ)^(13/10:ℝ) = (a:ℝ)^(2/15:ℝ)*(a:ℝ)^(1+1/(6:ℝ)) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr aPos)]
      congr 1
      norm_num
    rw [split] at bound
    have realMass : (w:ℝ)^7 ≤ ∑ i, ((full i).length:ℝ) := by exact_mod_cast mass
    calc
      _ ≤ K*((a:ℝ)^(2/15:ℝ)*(a:ℝ)^(1+1/(6:ℝ))) := bound
      _ ≤ K*((a:ℝ)^(2/15:ℝ)*((4*(A:ℝ))^7*(w:ℝ)^7)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scaled (by positivity)) (zero_le_one.trans Kone)
      _ = D*(a:ℝ)^(2/15:ℝ)*(w:ℝ)^7 := by dsimp only [D]; ring
      _ ≤ _ := by
        apply mul_le_mul _ realMass (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith only [Epos]) (by positivity)
  · obtain ⟨singletonDistinct,singletonValid,_,singletonMass⟩ := diagonal_singletons 1 k
    have singletonAll (d : ℕ) : IsEmpty (Bridge (Before (fun i : Fin 1 => [i])) d) :=
      (diagonal_singletons 1 (d+2)).2.2.1 le_rfl
    have atMost : A*b ≤ A*N := Nat.mul_le_mul_left _ (le_of_not_ge enough)
    have len (i) : (half i).length ≤ n := by
      simpa only [Fintype.card_fin,List.toFinset_card_of_nodup (valid i).2] using
        Finset.card_le_univ (half i).toFinset
    have mass : (∑ i, (half i).length) ≤ (A*N)^2 := calc
      _ ≤ ∑ _ : Fin p, n := sum_le_sum (fun i _ => len i)
      _ = p*n := by simp
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (pBound.trans atMost) (nBound.trans atMost)
    have massReal : (∑ i, ((half i).length:ℝ)) ≤ E := by dsimp only [E]; exact_mod_cast mass
    have factor : 1 ≤ (a:ℝ)^(2/15:ℝ) := Real.one_le_rpow (by exact_mod_cast aPos) (by norm_num)
    refine ⟨1,bPos,(fun i => [i]),singletonDistinct,singletonValid,singletonAll,
      diagonal_singletons_caps (by decide),singletonMass.trans_le (hn.trans_le dense),?_⟩
    have realMass : (∑ i : Fin 1, (([i] : List (Fin 1)).length:ℝ)) = 1 := by simp
    rw [realMass,mul_one]
    exact massReal.trans ((by linarith only [Dlarge] : E≤D+E).trans
      (le_mul_of_one_le_right (by linarith only [Dlarge,Epos]) factor))

/-- Round the field order down using both budgets. The power guards bound the loss on the other side. -/
private theorem power_dyadic_budget_scale {a b A u v base : ℕ}
    (bLarge : 2 ≤ b) (order : b ≤ a) (Apos : 0 < A) (uPos : 0 < u) (uv : u ≤ v)
    (smallScale : 2^(u+1) ≤ base) (largeScale : 2^(v+1) ≤ base)
    (upperScale : 2^((u+1)*v) ≤ base^u) (lowerScale : 2^((v+1)*u) ≤ base^v)
    (below : b^v ≤ A*a^u) (above : a^u ≤ A*b^v) :
    ∃ e : ℕ, let q := 2^e
      let B := base*A
      2*q^u ≤ b ∧ 2*q^v ≤ a ∧ b ≤ B*q^u ∧ a ≤ B*q^v := by
  let l := Nat.log (2^u) (b/2)
  let r := Nat.log (2^v) (a/2)
  let e := min l r
  let q := 2^e
  let B := base*A
  have vPos : 0 < v := uPos.trans_le uv
  have bPos : 0 < b/2 := by omega
  have aPos : 0 < a/2 := by omega
  have baseU : 1 < 2^u := one_lt_pow₀ (by decide) uPos.ne'
  have baseV : 1 < 2^v := one_lt_pow₀ (by decide) vPos.ne'
  have qU : q^u = (2^u)^e := by dsimp [q]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have qV : q^v = (2^v)^e := by dsimp [q]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have uFit : q^u ≤ b/2 := by
    rw [qU]
    exact (Nat.pow_le_pow_right (by positivity) (min_le_left l r)).trans
      (Nat.pow_log_le_self _ bPos.ne')
  have vFit : q^v ≤ a/2 := by
    rw [qV]
    exact (Nat.pow_le_pow_right (by positivity) (min_le_right l r)).trans
      (Nat.pow_log_le_self _ aPos.ne')
  have powerAbsorbs {i j : ℕ} (iPos : 0 < i) (exponent : 2^j ≤ base^i) :
      A*2^j ≤ B^i := calc
    _ ≤ A^i*2^j := Nat.mul_le_mul_right _ (Nat.le_self_pow iPos.ne' _)
    _ ≤ A^i*base^i := Nat.mul_le_mul_left _ exponent
    _ = _ := by dsimp [B]; rw [mul_pow, Nat.mul_comm]
  refine ⟨e, by rw [qU]; omega, by rw [qV]; omega, ?_⟩
  rcases le_total l r with lSmall | rSmall
  · have bound : b/2 < 2^u*q^u := by
      rw [qU, show e = l from min_eq_left lSmall, mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self baseU _
    have bBound : b ≤ 2^(u+1)*q^u := by
      calc
        _ ≤ 2*(2^u*q^u) := by omega
        _ = _ := by rw [pow_succ]; ring
    have constant : 2^(u+1) ≤ B := smallScale.trans (Nat.le_mul_of_pos_right _ Apos)
    have aBound : a^u ≤ (B*q^v)^u := calc
      _ ≤ A*b^v := above
      _ ≤ A*(2^(u+1)*q^u)^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bBound v)
      _ = (A*2^((u+1)*v))*q^(u*v) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
      _ ≤ B^u*q^(u*v) := Nat.mul_le_mul_right _ (powerAbsorbs uPos upperScale)
      _ = _ := by rw [mul_pow B (q^v) u, ← pow_mul q v u, Nat.mul_comm v u]
    exact ⟨bBound.trans (Nat.mul_le_mul_right _ constant), (Nat.pow_le_pow_iff_left uPos.ne').mp aBound⟩
  · have bound : a/2 < 2^v*q^v := by
      rw [qV, show e = r from min_eq_right rSmall, mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self baseV _
    have aBound : a ≤ 2^(v+1)*q^v := by
      calc
        _ ≤ 2*(2^v*q^v) := by omega
        _ = _ := by rw [pow_succ]; ring
    have constant : 2^(v+1) ≤ B := largeScale.trans (Nat.le_mul_of_pos_right _ Apos)
    have bBound : b^v ≤ (B*q^u)^v := calc
      _ ≤ A*a^u := below
      _ ≤ A*(2^(v+1)*q^v)^u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aBound u)
      _ = (A*2^((v+1)*u))*q^(v*u) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
      _ ≤ B^v*q^(v*u) := Nat.mul_le_mul_right _ (powerAbsorbs vPos lowerScale)
      _ = _ := by rw [mul_pow B (q^u) v, ← pow_mul q u v, Nat.mul_comm u v]
    exact ⟨(Nat.pow_le_pow_iff_left vPos.ne').mp bBound, aBound.trans (Nat.mul_le_mul_right _ constant)⟩

/-- At these scales the cubic mass bound and the linear term both fit the seed mass. -/
private theorem half_three_mass_at_power_scale {n p q B u v w : ℕ}
    (qPos : 0 < q) (Bpos : 0 < B) (scale : (u+v)*2 = w*3) (vw : v ≤ w)
    (small : min n p ≤ B*q^u) (large : max n p ≤ B*q^v)
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 3) :
    (∑ i, (rows i).length) ≤ 16*B^2*q^w := by
  have prod : n*p ≤ (B*q^u)*(B*q^v) := by
    rcases le_total n p with le | gt
    · rw [min_eq_left le] at small
      rw [max_eq_right le] at large
      exact Nat.mul_le_mul small large
    · rw [min_eq_right gt] at small
      rw [max_eq_left gt] at large
      rw [Nat.mul_comm n p]
      exact Nat.mul_le_mul small large
  rcases half_three_mass_cubic_or_linear rows simple half le_rfl with linear | cubic
  · have cap : 8*(n+p) ≤ 16*B^2*q^w := calc
      _ ≤ 8*(B*q^v+B*q^v) := Nat.mul_le_mul_left _
        (Nat.add_le_add ((le_max_left _ _).trans large) ((le_max_right _ _).trans large))
      _ = 16*(B*q^v) := by ring
      _ ≤ 16*(B^2*q^w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_right qPos vw))
      _ = _ := by ring
    exact linear.trans cap
  · apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
    calc
      _ ≤ 1024*(n*p)^2 := cubic
      _ ≤ 1024*((B*q^u)*(B*q^v))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prod _)
      _ = 1024*(B^2*q^(u+v))^2 := by rw [pow_add]; ring
      _ = (1024*B^4)*q^(w*3) := by rw [mul_pow, ← pow_mul q, scale]; ring
      _ ≤ (16^3*B^6)*q^(w*3) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right Bpos (by decide)))
      _ = _ := by rw [pow_mul q]; ring

/-- Compare to a regular seed while using disjoint padding only to certify the exact half maximum. -/
private theorem literal_full_three_comparison_of_power_scale
    (u v w t base A : ℕ) (Apos : 0 < A) (uPos : 0 < u) (uv : u ≤ v) (vw : v ≤ w)
    (volume : (u+v)*2 = w*3) (reservePower : v < 2*u) (smallWidth : w ≤ (2*u-v)*t)
    (smallScale : 2^(u+1) ≤ base) (largeScale : 2^(v+1) ≤ base)
    (upperScale : 2^((u+1)*v) ≤ base^u) (lowerScale : 2^((v+1)*u) ≤ base^v)
    (seed : ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
      ∀ {n₀ p₀ : ℕ}, ((n₀ = q^u ∧ p₀ = q^v) ∨ (n₀ = q^v ∧ p₀ = q^u)) →
      ∃ rows : Fin p₀ → List (Fin n₀), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        listOutputAverageCaps rows ∧ (∑ i, (rows i).length) = q^w)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (below : (min n p)^v ≤ A*(max n p)^u)
    (above : (max n p)^u ≤ A*(min n p)^v)
    (eligible : ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 3) :
    let B := base*A
    ∃ half : Fin p → List (Fin n), Function.Injective half ∧
      (∀ i, half i ≠ [] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (half i).length) ∧
      ∃ n₀ ≤ n, ∃ p₀ ≤ p, ∃ full : Fin p₀ → List (Fin n₀), Function.Injective full ∧
        (∀ i, full i ≠ [] ∧ (full i).Nodup) ∧ BridgeFree (Before full) 3 ∧
        listOutputAverageCaps full ∧ (∑ i, (full i).length) ≤ ∑ i, (half i).length ∧
        (∑ i, (half i).length) ≤ 16*B^2*(4*B)^t*(∑ i, (full i).length) := by
  let a := max n p
  let b := min n p
  let B := base*A
  have basePos : 0 < base := (by positivity : 0 < 2^(u+1)).trans_le smallScale
  have Bpos : 0 < B := by positivity
  obtain ⟨half, distinct, valid, free, best, dense, _⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp eligible
  refine ⟨half, distinct, valid, free, best, ?_⟩
  have smallWitness (mass : (∑ i, (half i).length) ≤ 16*B^2*(4*B)^t) :
      ∃ n₀ ≤ n, ∃ p₀ ≤ p, ∃ full : Fin p₀ → List (Fin n₀), Function.Injective full ∧
        (∀ i, full i ≠ [] ∧ (full i).Nodup) ∧ BridgeFree (Before full) 3 ∧
        listOutputAverageCaps full ∧ (∑ i, (full i).length) ≤ ∑ i, (half i).length ∧
        (∑ i, (half i).length) ≤ 16*B^2*(4*B)^t*(∑ i, (full i).length) := by
    obtain ⟨unique, present, allowed, count⟩ := diagonal_singletons 1 3
    refine ⟨1, hn, 1, hp, (fun i => [i]), unique, present, allowed, diagonal_singletons_caps (by decide), ?_, ?_⟩
    · rw [count]
      exact hn.trans_le dense
    · simpa only [count, Nat.mul_one] using mass
  by_cases bLarge : 2 ≤ b
  · obtain ⟨e, smallFit, largeFit, smallBound, largeBound⟩ :=
      power_dyadic_budget_scale bLarge (min_le_max (a := n) (b := p)) Apos uPos uv
        smallScale largeScale upperScale lowerScale below above
    let q := 2^e
    have qPos : 0 < q := by positivity
    have massBound := half_three_mass_at_power_scale qPos Bpos volume vw smallBound largeBound half
      (fun i => (valid i).2) free
    by_cases qLarge : 4*B ≤ q^(2*u-v)
    · have ePos : e ≠ 0 := by
        intro zero
        have eq : q = 1 := by simp [q,zero]
        rw [eq, one_pow] at qLarge
        omega
      let : Fact (Nat.Prime 2) := ⟨by decide⟩
      let K := GaloisField 2 e
      let : Fintype K := Fintype.ofFinite K
      have card : Fintype.card K = q := (Nat.card_eq_fintype_card).symm.trans (GaloisField.card 2 e ePos)
      have powerOrder : q^u ≤ q^v := Nat.pow_le_pow_right qPos uv
      obtain ⟨n₀, p₀, shape, nFit, pFit, left⟩ : ∃ n₀ p₀ : ℕ,
          ((n₀ = q^u ∧ p₀ = q^v) ∨ (n₀ = q^v ∧ p₀ = q^u)) ∧
          2*n₀ ≤ n ∧ p₀ ≤ p ∧ q^u ≤ n₀ := by
        rcases le_total n p with order | order
        · exact ⟨q^u, q^v, Or.inl ⟨rfl,rfl⟩,
            by simpa [b,min_eq_left order] using smallFit,
            (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (by simpa [a,max_eq_right order] using largeFit),
            le_rfl⟩
        · exact ⟨q^v, q^u, Or.inr ⟨rfl,rfl⟩,
            by simpa [a,max_eq_left order] using largeFit,
            (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (by simpa [b,min_eq_right order] using smallFit),
            powerOrder⟩
      have verticesFit : n₀ ≤ n := by omega
      have room : q^u ≤ n-n₀ := by omega
      have reserve : p ≤ (n-n₀)^2/4 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
        calc
          p*4 ≤ (B*q^v)*4 := Nat.mul_le_mul_right _ ((le_max_right _ _).trans largeBound)
          _ = (4*B)*q^v := by ring
          _ ≤ q^(2*u-v)*q^v := Nat.mul_le_mul_right _ qLarge
          _ = (q^u)^2 := by rw [← pow_add, ← pow_mul q, show 2*u-v+v = u*2 by omega]
          _ ≤ (n-n₀)^2 := Nat.pow_le_pow_left room _
      have fitted : (n₀ = (Fintype.card K)^u ∧ p₀ = (Fintype.card K)^v) ∨
          (n₀ = (Fintype.card K)^v ∧ p₀ = (Fintype.card K)^u) := by rwa [card]
      obtain ⟨rows, unique, present, allowed, caps, mass⟩ := seed K fitted
      rw [card] at mass
      obtain ⟨padded, uniquePadded, validPadded, allowedPadded, paddedMass⟩ :=
        literal_full_extend_with_reserve rows unique present allowed verticesFit pFit reserve
      refine ⟨n₀, verticesFit, p₀, pFit, rows, unique, present, allowed, caps,
        paddedMass.trans (best padded uniquePadded validPadded allowedPadded.halfFree), ?_⟩
      rw [mass]
      exact massBound.trans (by
        change 16*B^2*q^w ≤ 16*B^2*(4*B)^t*q^w
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))
    · have smallMass : q^w ≤ (4*B)^t := calc
        _ ≤ q^((2*u-v)*t) := Nat.pow_le_pow_right qPos smallWidth
        _ = (q^(2*u-v))^t := pow_mul q _ _
        _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_of_not_ge qLarge)) t
      exact smallWitness (massBound.trans (Nat.mul_le_mul_left _ smallMass))
  · have bOne : b = 1 := by have positive := lt_min hn hp; dsimp [b] at *; omega
    have aBound : a ≤ A := by
      have power : a^u ≤ A*b^v := above
      rw [bOne, one_pow, Nat.mul_one] at power
      exact (Nat.le_self_pow uPos.ne' a).trans power
    have small : min n p ≤ B*1^u := by simp [← show b = min n p from rfl,bOne]; omega
    have large : max n p ≤ B*1^v := by
      simp only [one_pow, Nat.mul_one]
      exact aBound.trans (Nat.le_mul_of_pos_left _ (by positivity))
    apply smallWitness
    exact (half_three_mass_at_power_scale (q := 1) (by decide) Bpos volume vw small large half
      (fun i => (valid i).2) free).trans (by
        simp only [one_pow, Nat.mul_one]
        exact Nat.le_mul_of_pos_right _ (by positivity))


/-- At cutoff three, budgets whose fourth and fifth powers are within a
fixed factor have a regular full witness carrying a constant share of
the literal half maximum. All caps use the witness's own averages. -/
theorem localOrderDistinctExtremal_full_three_at_quadratic_scale (A : ℕ) (Apos : 0 < A)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (below : (min n p)^5 ≤ A*(max n p)^4)
    (above : (max n p)^4 ≤ A*(min n p)^5)
    (eligible : ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 3) :
    ∃ half : Fin p → List (Fin n), Function.Injective half ∧
      (∀ i, half i ≠ [] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (half i).length) ∧
      ∃ v ≤ n, ∃ r ≤ p, ∃ full : Fin r → List (Fin v), Function.Injective full ∧
        (∀ i, full i ≠ [] ∧ (full i).Nodup) ∧ BridgeFree (Before full) 3 ∧
        listOutputAverageCaps full ∧ (∑ i, (full i).length) ≤ ∑ i, (half i).length ∧
        (∑ i, (half i).length) ≤ 16*(128*A)^2*(4*(128*A))^2*(∑ i, (full i).length) := by
  apply literal_full_three_comparison_of_power_scale 4 5 6 2 128 A Apos
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ hn hp below above eligible
  intro F field finite
  dsimp only
  intro n₀ p₀ shape
  let q := Fintype.card F
  obtain ⟨len, degree, sized, lenPos, product⟩ : ∃ len degree : ℕ,
      ((n₀ = q^4 ∧ p₀ = q^5 ∧ len = q ∧ degree = q^2) ∨
        (n₀ = q^5 ∧ p₀ = q^4 ∧ len = q^2 ∧ degree = q)) ∧
      0 < len ∧ p₀*len = q^6 := by
    have qPos : 0 < q := Fintype.card_pos
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨q, q^2, Or.inl ⟨rfl,rfl,rfl,rfl⟩, qPos, by ring⟩
    · exact ⟨q^2, q, Or.inr ⟨rfl,rfl,rfl,rfl⟩, by positivity, by ring⟩
  obtain ⟨rows, unique, sizes, free, mass, _, caps⟩ := quadratic_full_three_rows F sized
  exact ⟨rows, unique, fun i => ⟨List.length_pos_iff.mp ((sizes i).2.symm ▸ lenPos), (sizes i).1⟩,
    free, caps, mass.trans product⟩

/-- At cutoff three, budgets whose seventh and eighth powers are within a
fixed factor have a regular full witness carrying a constant share of
the literal half maximum. All caps use the witness's own averages. -/
theorem localOrderDistinctExtremal_full_three_at_hermitian_scale (A : ℕ) (Apos : 0 < A)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (below : (min n p)^8 ≤ A*(max n p)^7)
    (above : (max n p)^7 ≤ A*(min n p)^8)
    (eligible : ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ HalfBridgeFree (Before rows) 3) :
    ∃ half : Fin p → List (Fin n), Function.Injective half ∧
      (∀ i, half i ≠ [] ∧ (half i).Nodup) ∧ HalfBridgeFree (Before half) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (half i).length) ∧
      ∃ v ≤ n, ∃ r ≤ p, ∃ full : Fin r → List (Fin v), Function.Injective full ∧
        (∀ i, full i ≠ [] ∧ (full i).Nodup) ∧ BridgeFree (Before full) 3 ∧
        listOutputAverageCaps full ∧ (∑ i, (full i).length) ≤ ∑ i, (half i).length ∧
        (∑ i, (half i).length) ≤ 16*(1024*A)^2*(4*(1024*A))^2*(∑ i, (full i).length) := by
  apply literal_full_three_comparison_of_power_scale 7 8 10 2 1024 A Apos
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ hn hp below above eligible
  intro F field finite
  dsimp only
  intro n₀ p₀ shape
  let q := Fintype.card F
  obtain ⟨len, degree, sized, lenPos, product⟩ : ∃ len degree : ℕ,
      ((n₀ = q^7 ∧ p₀ = q^8 ∧ len = q^2 ∧ degree = q^3) ∨
        (n₀ = q^8 ∧ p₀ = q^7 ∧ len = q^3 ∧ degree = q^2)) ∧
      0 < len ∧ p₀*len = q^10 := by
    have qPos : 0 < q := Fintype.card_pos
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨q^2, q^3, Or.inl ⟨rfl,rfl,rfl,rfl⟩, by positivity, by ring⟩
    · exact ⟨q^3, q^2, Or.inr ⟨rfl,rfl,rfl,rfl⟩, by positivity, by ring⟩
  obtain ⟨rows, unique, sizes, free, mass, _, caps⟩ := hermitian_full_three_rows F sized
  exact ⟨rows, unique, fun i => ⟨List.length_pos_iff.mp ((sizes i).2.symm ▸ lenPos), (sizes i).1⟩,
    free, caps, mass.trans product⟩

private theorem hermitian_restricted_mass_bounds {q : ℕ} (large : 4 ≤ q) :
    let W := (q^2-1)*(q^3-1)*q^5
    W ≤ q^10 ∧ q^10 ≤ W+2*q^8 ∧ q^10 ≤ 2*W := by
  let W := (q^2-1)*(q^3-1)*q^5
  have qPos : 0 < q := by omega
  have sqPos : 1 ≤ q^2 := one_le_pow₀ (by omega)
  have cubePos : 1 ≤ q^3 := one_le_pow₀ (by omega)
  have scale : W+q^7+q^8 = q^10+q^5 := by
    have e : ((q^2-1)+1)*((q^3-1)+1)*q^5 = q^10 := by
      rw [Nat.sub_add_cancel sqPos, Nat.sub_add_cancel cubePos]
      ring
    have first : (q^2-1)*q^5+q^5 = q^7 := by
      calc
        _ = ((q^2-1)+1)*q^5 := by ring
        _ = _ := by rw [Nat.sub_add_cancel sqPos]; ring
    have second : (q^3-1)*q^5+q^5 = q^8 := by
      calc
        _ = ((q^3-1)+1)*q^5 := by ring
        _ = _ := by rw [Nat.sub_add_cancel cubePos]; ring
    have expand : ((q^2-1)+1)*((q^3-1)+1)*q^5 =
        W+((q^2-1)*q^5+q^5)+((q^3-1)*q^5+q^5)-q^5 := by
      have same : W+((q^2-1)*q^5+q^5)+((q^3-1)*q^5+q^5) =
          ((q^2-1)+1)*((q^3-1)+1)*q^5+q^5 := by dsimp [W]; ring
      rw [same, Nat.add_sub_cancel]
    omega
  have qFive : q^5 ≤ q^7 := Nat.pow_le_pow_right qPos (by decide)
  have qSeven : q^7 ≤ q^8 := Nat.pow_le_pow_right qPos (by decide)
  have qEight : 4*q^8 ≤ q^10 := calc
    _ ≤ q^2*q^8 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring
  omega

private theorem hermitian_budget_product_envelope {n p N P q : ℕ} (large : 4 ≤ q)
    (shape : (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nFits : N ≤ n) (pFits : P ≤ p) (volume : 8*(n*p) ≤ 11*q^15) :
    8*n ≤ 11*N ∧ 8*p ≤ 11*P ∧ 8*(4*n+p) ≤ 47*q^8 := by
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have exactVolume : N*P = q^15 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits (exactVolume ▸ volume)
  have jump : 4*q^7 ≤ q^8 := calc
    _ ≤ q*q^7 := Nat.mul_le_mul_right _ large
    _ = _ := by ring
  have bound : 4*(4*N+P) ≤ 17*q^8 := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  exact ⟨nCap,pCap,by omega⟩

/-- A product bound around either Hermitian field budget suffices for the
four-times mass comparison. The two dimensions grow independently. -/
theorem half_three_mass_le_four_in_hermitian_volume_range {n p N P q cutoff : ℕ} (large : 4 ≤ q)
    (shape : (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nFits : N ≤ n) (pFits : P ≤ p) (product : 8*(n*p) ≤ 11*q^15)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*((q^2-1)*(q^3-1)*q^5) := by
  have hn : 0 < n := (show 0 < N by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity).trans_le nFits
  have hp : 0 < p := (show 0 < P by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity).trans_le pFits
  have charge := (hermitian_budget_product_envelope large shape nFits pFits product).2.2
  let W := (q^2-1)*(q^3-1)*q^5
  have balance : q^10 ≤ W+2*q^8 := (hermitian_restricted_mass_bounds large).2.1
  have scale : 95*q^8 ≤ 6*q^10 := calc
    _ ≤ (6*q^2)*q^8 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring
  have volume : (8*(n*p))^2 ≤ 121*(q^10)^3 := by
    calc
      _ ≤ (11*q^15)^2 := Nat.pow_le_pow_left product 2
      _ = _ := by ring
  exact half_three_mass_le_four_of_scaled_product hn hp volume balance (by omega)
    paths simple half three

/-- The residual mass bound for budgets up to nine eighths above either
full Hermitian budget. This uses a seed with one fewer layer and one
fewer slope. -/
theorem half_three_mass_le_four_near_hermitian_budgets {n p N P q cutoff : ℕ} (large : 4 ≤ q)
    (shape : (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nBounds : N ≤ n ∧ 8*n ≤ 9*N) (pBounds : P ≤ p ∧ 8*p ≤ 9*P)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*((q^2-1)*(q^3-1)*q^5) := by
  have volume : N*P = q^15 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have product : 8*(n*p) ≤ 11*q^15 := by
    have scale : 8*(8*(n*p)) ≤ 8*(11*q^15) := calc
      _ = (8*n)*(8*p) := by ring
      _ ≤ (9*N)*(9*P) := Nat.mul_le_mul nBounds.2 pBounds.2
      _ = 81*q^15 := by rw [← volume]; ring
      _ ≤ _ := by omega
    omega
  exact half_three_mass_le_four_in_hermitian_volume_range large shape nBounds.1 pBounds.1
    product paths simple half three

/-- At field orders of at least eight, the Hermitian volume comparison
admits a factor two over the field budget product. -/
theorem half_three_mass_le_four_in_hermitian_double_volume_range {n p N P q cutoff : ℕ} (large : 8 ≤ q)
    (shape : (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nFits : N ≤ n) (pFits : P ≤ p) (volume : n*p ≤ 2*q^15)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*((q^2-1)*(q^3-1)*q^5) := by
  have qPos : 0 < q := by omega
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have baseVolume : N*P = q^15 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have product : 1*(n*p) ≤ 2*(N*P) := by simpa [baseVolume] using volume
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits product
  simp only [Nat.one_mul] at nCap pCap
  have qOrder : q^7 ≤ q^8 := Nat.pow_le_pow_right qPos (by decide)
  have dims : N ≤ q^8 ∧ P ≤ q^8 := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨qOrder,le_rfl⟩
    · exact ⟨le_rfl,qOrder⟩
  have nFull := nCap.trans (Nat.mul_le_mul_left 2 dims.1)
  have pFull := pCap.trans (Nat.mul_le_mul_left 2 dims.2)
  have square : (n*p)^2 ≤ 4*(q^10)^3 := by
    calc
      _ ≤ (2*q^15)^2 := Nat.pow_le_pow_left volume 2
      _ = _ := by ring
  have balanced := (hermitian_restricted_mass_bounds (by omega : 4 ≤ q)).2.1
  have charge : 50*q^8 ≤ q^10 := by
    calc
      _ ≤ q^2*q^8 := Nat.mul_le_mul_right _ ((by decide : 50 ≤ 8^2).trans (Nat.pow_le_pow_left large 2))
      _ = _ := by ring
  exact half_three_mass_le_four_of_product_factor_two (Npos.trans_le nFits) (Ppos.trans_le pFits)
    square balanced (by omega) paths simple half three

/-- At the stated field order, this mass comparison allows three times the field budget product. -/
theorem half_three_mass_le_four_in_hermitian_triple_volume_range {n p N P q cutoff : ℕ} (large : 34 ≤ q)
    (shape : (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nFits : N ≤ n) (pFits : P ≤ p) (volume : n*p ≤ 3*q^15)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (Before paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*((q^2-1)*(q^3-1)*q^5) := by
  have qPos : 0 < q := by omega
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have baseVolume : N*P = q^15 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have product : 1*(n*p) ≤ 3*(N*P) := by simpa [baseVolume] using volume
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits product
  simp only [Nat.one_mul] at nCap pCap
  have qOrder : q^7 ≤ q^8 := Nat.pow_le_pow_right qPos (by decide)
  have dims : N ≤ q^8 ∧ P ≤ q^8 := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨qOrder,le_rfl⟩
    · exact ⟨le_rfl,qOrder⟩
  have nFull := nCap.trans (Nat.mul_le_mul_left 3 dims.1)
  have pFull := pCap.trans (Nat.mul_le_mul_left 3 dims.2)
  have square : (1*(n*p))^2 ≤ 3^2*(q^10)^3 := by
    calc
      _ ≤ (3*q^15)^2 := Nat.pow_le_pow_left (by simpa using volume) 2
      _ = _ := by ring
  have balanced := (hermitian_restricted_mass_bounds (by omega : 4 ≤ q)).2.1
  have charge : 5486*q^8 ≤ 5*q^10 := by
    calc
      _ ≤ (5*q^2)*q^8 := Nat.mul_le_mul_right _ ((by decide : 5486 ≤ 5*34^2).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large 2)))
      _ = _ := by ring
  exact half_three_mass_le_four_of_latest_hit_budget (divisor := 41) (threshold := 155)
    (Npos.trans_le nFits) (Ppos.trans_le pFits) (by decide) (by decide)
    square (by decide) balanced (by omega) paths simple half three

/-- The Hermitian starting-average caps extend to a product-bounded range above either field budget. -/
private theorem hermitian_frozen_full_three_of_axis_bounds (F : Type*)
    [Field F] [Fintype F] (large : 4 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nFits : N ≤ n) (pFits : P ≤ p)
    (nCap : n ≤ 3*N) (pCap : p ≤ 3*P)
    (upperMass : ∀ paths : Fin p → List (Fin n), (∀ i, (paths i).Nodup) →
      HalfBridgeFree (Before paths) 3 →
      (∑ i, (paths i).length) ≤ 4*((((Fintype.card F)^2-1)*((Fintype.card F)^3-1))*(Fintype.card F)^5)) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (q^2-1)*(q^3-1)*q^5 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  change (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7) at shape
  have qLarge : 4 ≤ q := large
  let a := q^2-1
  let b := q^3-1
  let W := a*b*q^5
  have qPos : 0 < q := Fintype.card_pos
  have qSquare : 16 ≤ q^2 := Nat.pow_le_pow_left qLarge 2
  have aTwo : 2 ≤ a := by dsimp [a]; omega
  have bTwo : 2 ≤ b := by
    have scale : q^2 ≤ q^3 := Nat.pow_le_pow_right qPos (by decide)
    dsimp [a,b] at *; omega
  have aFits : a ≤ q^2 := Nat.sub_le _ _
  have bFits : b ≤ q^3 := Nat.sub_le _ _
  have aRoom : a*q^5+q^5 = q^7 := by
    calc
      _ = (a+1)*q^5 := by ring
      _ = _ := by
        rw [show a+1 = q^2 from Nat.sub_add_cancel (one_le_pow₀ (by omega))]
        ring
  have bRoom : b*q^5+q^5 = q^8 := by
    calc
      _ = (b+1)*q^5 := by ring
      _ = _ := by
        rw [show b+1 = q^3 from Nat.sub_add_cancel (one_le_pow₀ (by omega))]
        ring
  obtain ⟨v,r,len,deg,fieldShape,vFit,rFit,spare,lenPos,measure⟩ :
      ∃ v r len deg : ℕ,
        ((v = a*q^5 ∧ r = b*q^5 ∧ len = a ∧ deg = b) ∨
          (v = b*q^5 ∧ r = a*q^5 ∧ len = b ∧ deg = a)) ∧
        v ≤ N ∧ r ≤ P ∧ q^5 ≤ N-v ∧ 0 < len ∧ N*deg ≤ q^10 ∧ P*len ≤ q^10 := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨a*q^5,b*q^5,a,b,Or.inl ⟨rfl,rfl,rfl,rfl⟩,
        by omega,by omega,by omega,by omega,?_,?_⟩
      · exact (Nat.mul_le_mul_left _ bFits).trans_eq (by ring)
      · exact (Nat.mul_le_mul_left _ aFits).trans_eq (by ring)
    · refine ⟨b*q^5,a*q^5,b,a,Or.inr ⟨rfl,rfl,rfl,rfl⟩,
        by omega,by omega,by omega,by omega,?_,?_⟩
      · exact (Nat.mul_le_mul_left _ aFits).trans_eq (by ring)
      · exact (Nat.mul_le_mul_left _ bFits).trans_eq (by ring)
  have hn : 0 < n := (show 0 < N by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity).trans_le nFits
  have hp : 0 < p := (show 0 < P by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity).trans_le pFits
  have pOuter : P ≤ q^8 := by
    rcases shape with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact le_rfl
    · exact Nat.pow_le_pow_right qPos (by decide)
  have spareInOriginal : q^5 ≤ n-v := spare.trans (Nat.sub_le_sub_right nFits _)
  have reserve : p ≤ (n-v)^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have pBound := pCap.trans (Nat.mul_le_mul_left 3 pOuter)
    calc
      _ ≤ 12*q^8 := by omega
      _ ≤ q^2*q^8 := Nat.mul_le_mul_right _ (by omega)
      _ = (q^5)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left spareInOriginal _
  obtain ⟨rows,unique,lengths,free,mass,degrees,_⟩ :=
    hermitian_full_three_rows_on_slopes_and_layers F aTwo bTwo aFits bFits fieldShape
  have present (i) : rows i ≠ [] ∧ (rows i).Nodup :=
    ⟨List.length_pos_iff.mp ((lengths i).2.symm ▸ lenPos),(lengths i).1⟩
  obtain ⟨padded,paddedDistinct,paddedValid,paddedFree,paddedMass⟩ :=
    literal_full_extend_with_reserve rows unique present free (vFit.trans nFits) (rFit.trans pFits) reserve
  obtain ⟨paths,distinct,valid,half,best,_,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp ⟨padded,paddedDistinct,paddedValid,paddedFree.halfFree⟩
  let M := ∑ i, (paths i).length
  have pairBalance : v*deg = W ∧ r*len = W := by
    rcases fieldShape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> constructor <;> dsimp only [W] <;> ring
  have exactMass : (∑ i, (rows i).length) = W := mass.trans pairBalance.2
  have retain : (∑ i, (rows i).length) ≤ M :=
    paddedMass.trans (best padded paddedDistinct paddedValid paddedFree.halfFree)
  have lower : W ≤ M := exactMass.symm.trans_le retain
  have upper : M ≤ 4*W := upperMass paths (fun i => (valid i).2) half
  have scale : 3*q^10 ≤ 4*W := by
    have balance : q^10 ≤ W+2*q^8 := (hermitian_restricted_mass_bounds large).2.1
    have cost : 8*q^8 ≤ q^10 := calc
      _ ≤ q^2*q^8 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    omega
  have capsAt {budget ambient actual width : ℕ} (pos : 0 < budget) (fit : actual ≤ budget)
      (near : budget ≤ 3*ambient) (actualMass : actual*width = W) (capacity : ambient*width ≤ q^10) :
      (M:ℝ)/(4*(budget:ℝ)) ≤ width ∧ (width:ℝ) ≤ 4*(M:ℝ)/budget := by
    have enough : W ≤ budget*width := actualMass.symm.trans_le (Nat.mul_le_mul_right _ fit)
    have limited : budget*width ≤ 3*q^10 := calc
      _ ≤ (3*ambient)*width := Nat.mul_le_mul_right _ near
      _ = 3*(ambient*width) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ capacity
    have lengthCap : budget*width ≤ 4*M := by omega
    have realPos : (0:ℝ) < budget := Nat.cast_pos.mpr pos
    have lowerReal : (M:ℝ) ≤ 4*((budget:ℝ)*width) :=
      by exact_mod_cast upper.trans (Nat.mul_le_mul_left 4 enough)
    have upperReal : (budget:ℝ)*width ≤ 4*(M:ℝ) := by exact_mod_cast lengthCap
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ realPos).mpr ?_⟩
    · convert lowerReal using 1
      ring
    · simpa only [mul_comm (width:ℝ)] using upperReal
  have caps : frozenListCaps n p M rows := by
    simp only [frozenListCaps,degrees,fun i => (lengths i).2]
    exact ⟨fun _ => capsAt hn (vFit.trans nFits) nCap pairBalance.1 measure.1,
      fun _ => capsAt hp (rFit.trans pFits) pCap pairBalance.2 measure.2⟩
  exact ⟨paths,distinct,valid,half,best,v,vFit.trans nFits,r,rFit.trans pFits,rows,unique,present,
    free,exactMass,retain,exactMass ▸ upper,caps⟩

theorem localOrderDistinctExtremal_frozen_full_three_in_hermitian_volume_range (F : Type*)
    [Field F] [Fintype F] (large : 4 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nFits : N ≤ n) (pFits : P ≤ p)
    (product : 8*(n*p) ≤ 11*(Fintype.card F)^15) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (q^2-1)*(q^3-1)*q^5 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  have ⟨nCap,pCap,_⟩ := hermitian_budget_product_envelope large shape nFits pFits product
  exact hermitian_frozen_full_three_of_axis_bounds F large shape nFits pFits (by omega) (by omega)
    (fun paths valid half => half_three_mass_le_four_in_hermitian_volume_range large shape nFits pFits
      product paths valid half le_rfl)

/-- If the Hermitian field order is at least eight, the starting caps
hold up to twice the field budget product. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_hermitian_double_volume_range (F : Type*)
    [Field F] [Fintype F] (large : 8 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nFits : N ≤ n) (pFits : P ≤ p)
    (product : n*p ≤ 2*(Fintype.card F)^15) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (q^2-1)*(q^3-1)*q^5 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  have qPos : 0 < q := Fintype.card_pos
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have baseVolume : N*P = q^15 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have retained : 1*(n*p) ≤ 2*(N*P) := by simpa [baseVolume] using product
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits retained
  simp only [Nat.one_mul] at nCap pCap
  exact hermitian_frozen_full_three_of_axis_bounds F (by omega) shape nFits pFits (by omega) (by omega)
    (fun paths valid half => half_three_mass_le_four_in_hermitian_double_volume_range large
      shape nFits pFits product paths valid half le_rfl)

/-- The starting-average caps hold up to three times the field budget product at the stated field order. -/
theorem localOrderDistinctExtremal_frozen_full_three_in_hermitian_triple_volume_range (F : Type*)
    [Field F] [Fintype F] (large : 34 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nFits : N ≤ n) (pFits : P ≤ p)
    (product : n*p ≤ 3*(Fintype.card F)^15) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (q^2-1)*(q^3-1)*q^5 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  have qPos : 0 < q := Fintype.card_pos
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have baseVolume : N*P = q^15 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have retained : 1*(n*p) ≤ 3*(N*P) := by simpa [baseVolume] using product
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits retained
  simp only [Nat.one_mul] at nCap pCap
  exact hermitian_frozen_full_three_of_axis_bounds F (by omega) shape nFits pFits nCap pCap
    (fun paths valid half => half_three_mass_le_four_in_hermitian_triple_volume_range large
      shape nFits pFits product paths valid half le_rfl)

/-- When both budgets are within nine eighths of either full Hermitian
budget, a regular restricted witness has all four caps at the starting
averages of the exact literal half maximum. -/
theorem localOrderDistinctExtremal_frozen_full_three_near_hermitian_budgets (F : Type*)
    [Field F] [Fintype F] (large : 4 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F; (N = q^7 ∧ P = q^8) ∨ (N = q^8 ∧ P = q^7))
    (nBounds : N ≤ n ∧ 8*n ≤ 9*N) (pBounds : P ≤ p ∧ 8*p ≤ 9*P) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = (q^2-1)*(q^3-1)*q^5 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  have volume : N*P = q^15 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have product : 8*(n*p) ≤ 11*q^15 := by
    have scale : 8*(8*(n*p)) ≤ 8*(11*q^15) := calc
      _ = (8*n)*(8*p) := by ring
      _ ≤ (9*N)*(9*P) := Nat.mul_le_mul nBounds.2 pBounds.2
      _ = 81*q^15 := by rw [← volume]; ring
      _ ≤ _ := by omega
    omega
  exact localOrderDistinctExtremal_frozen_full_three_in_hermitian_volume_range F
    large shape nBounds.1 pBounds.1 product

/-- Using both orientations extends the cutoff-three starting-average
comparison to a field budget with twice the number of rows. -/
theorem localOrderDistinctExtremal_frozen_full_three_at_doubled_hermitian_budgets
    (F : Type*) [Field F] [Fintype F] (large : 8 ≤ Fintype.card F) {n p N P : ℕ}
    (shape : let q := Fintype.card F
      (N = q^7 ∧ P = 2*q^8) ∨ (N = q^8 ∧ P = 2*q^7))
    (nFits : N ≤ n) (pFits : P ≤ p) (product : n*p ≤ 4*(Fintype.card F)^15) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      let q := Fintype.card F
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v), Function.Injective rows ∧
        (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) = 2*((q^2-1)*(q^3-1)*q^5) ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  let q := Fintype.card F
  change (N = q^7 ∧ P = 2*q^8) ∨ (N = q^8 ∧ P = 2*q^7) at shape
  have qLarge : 8 ≤ q := large
  have qPos : 0 < q := Fintype.card_pos
  let a := q^2-1
  let b := q^3-1
  let W := a*b*q^5
  have qSquare : 64 ≤ q^2 := Nat.pow_le_pow_left qLarge 2
  have qOrder : q^7 ≤ q^8 := Nat.pow_le_pow_right qPos (by decide)
  have aTwo : 2 ≤ a := by dsimp [a]; omega
  have bTwo : 2 ≤ b := by
    have scale : q^2 ≤ q^3 := Nat.pow_le_pow_right qPos (by decide)
    dsimp [a,b] at *; omega
  have aFits : a ≤ q^2 := Nat.sub_le _ _
  have bFits : b ≤ q^3 := Nat.sub_le _ _
  have aRoom : a*q^5+q^5 = q^7 := by
    calc
      _ = (a+1)*q^5 := by ring
      _ = _ := by
        rw [show a+1 = q^2 from Nat.sub_add_cancel (one_le_pow₀ (by omega))]
        ring
  have bRoom : b*q^5+q^5 = q^8 := by
    calc
      _ = (b+1)*q^5 := by ring
      _ = _ := by
        rw [show b+1 = q^3 from Nat.sub_add_cancel (one_le_pow₀ (by omega))]
        ring
  have Npos : 0 < N := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have Ppos : 0 < P := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> positivity
  have hn : 0 < n := Npos.trans_le nFits
  have hp : 0 < p := Ppos.trans_le pFits
  have vol : N*P = 2*q^15 := by rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring
  have prodFit : 1*(n*p) ≤ 2*(N*P) := by
    rw [Nat.one_mul, vol, show 2*(2*q^15) = 4*q^15 by ring]
    exact product
  obtain ⟨nCap,pCap⟩ := budget_axis_bounds_of_product Npos Ppos nFits pFits prodFit
  simp only [Nat.one_mul] at nCap pCap
  have nCeiling : n ≤ 2*q^8 := nCap.trans (Nat.mul_le_mul_left 2 (by
    rcases shape with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact qOrder
    · exact le_rfl))
  have pCeiling : p ≤ 4*q^8 := calc
    _ ≤ 2*P := pCap
    _ ≤ 2*(2*q^8) := Nat.mul_le_mul_left 2 (by
      rcases shape with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact le_rfl
      · exact Nat.mul_le_mul_left 2 qOrder)
    _ = _ := by ring
  obtain ⟨v,r,len,deg,fieldShape,vFit,rFit,spare,lenPos,nBase,pBase⟩ :
      ∃ v r len deg : ℕ,
        ((v = a*q^5 ∧ r = b*q^5 ∧ len = a ∧ deg = b) ∨
          (v = b*q^5 ∧ r = a*q^5 ∧ len = b ∧ deg = a)) ∧
        v ≤ N ∧ 2*r ≤ P ∧ q^5 ≤ N-v ∧ 0 < len ∧ N*deg ≤ q^10 ∧ P*len ≤ 2*q^10 := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨a*q^5,b*q^5,a,b,Or.inl ⟨rfl,rfl,rfl,rfl⟩,
        by omega,by omega,by omega,by omega,?_,?_⟩
      · exact (Nat.mul_le_mul_left _ bFits).trans_eq (by ring)
      · exact (Nat.mul_le_mul_left _ aFits).trans_eq (by ring)
    · refine ⟨b*q^5,a*q^5,b,a,Or.inr ⟨rfl,rfl,rfl,rfl⟩,
        by omega,by omega,by omega,by omega,?_,?_⟩
      · exact (Nat.mul_le_mul_left _ aFits).trans_eq (by ring)
      · exact (Nat.mul_le_mul_left _ bFits).trans_eq (by ring)
  have spareInOriginal : q^5 ≤ n-v := spare.trans (Nat.sub_le_sub_right nFits _)
  have reserve : p ≤ (n-v)^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    calc
      _ ≤ 16*q^8 := by omega
      _ ≤ q^2*q^8 := Nat.mul_le_mul_right _ (by omega)
      _ = (q^5)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left spareInOriginal _
  obtain ⟨rows,unique,lengths,free,mass,degrees,_⟩ :=
    hermitian_full_three_rows_in_both_orientations F aTwo bTwo aFits bFits fieldShape
  have present (i) : rows i ≠ [] ∧ (rows i).Nodup :=
    ⟨List.length_pos_iff.mp ((lengths i).2.symm ▸ lenPos),(lengths i).1⟩
  obtain ⟨padded,paddedDistinct,paddedValid,paddedFree,paddedMass⟩ :=
    literal_full_extend_with_reserve rows unique present free (vFit.trans nFits) (rFit.trans pFits) reserve
  obtain ⟨paths,distinct,valid,half,best,_,_⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp ⟨padded,paddedDistinct,paddedValid,paddedFree.halfFree⟩
  let M := ∑ i, (paths i).length
  have pairBalance : v*deg = W ∧ r*len = W := by
    rcases fieldShape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> constructor <;> dsimp only [W] <;> ring
  have exactMass : (∑ i, (rows i).length) = 2*W := by
    rw [mass,Nat.mul_assoc,pairBalance.2]
  have retain : (∑ i, (rows i).length) ≤ M :=
    paddedMass.trans (best padded paddedDistinct paddedValid paddedFree.halfFree)
  have lower : 2*W ≤ M := exactMass.symm.trans_le retain
  have massFit := (hermitian_restricted_mass_bounds (by omega : 4 ≤ q)).2.1
  have balance : 2*q^10 ≤ 2*W+4*q^8 := by dsimp only [W,a,b]; omega
  have square : (n*p)^2 ≤ 4*(2*q^10)^3 := calc
    _ ≤ (4*q^15)^2 := Nat.pow_le_pow_left product 2
    _ = 16*q^30 := by ring
    _ ≤ 32*q^30 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  have limit : 68*q^8 ≤ 2*q^10 := calc
    _ ≤ (2*q^2)*q^8 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have upper : M ≤ 4*(2*W) :=
    half_three_mass_le_four_of_product_factor_two hn hp square balance (by omega) paths
      (fun i => (valid i).2) half le_rfl
  have small : q^10 ≤ 2*W := (hermitian_restricted_mass_bounds (by omega : 4 ≤ q)).2.2
  have nScaled : n*deg ≤ 2*q^10 := calc
    _ ≤ (2*N)*deg := Nat.mul_le_mul_right _ nCap
    _ = 2*(N*deg) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ nBase
  have pScaled : p*len ≤ 4*q^10 := calc
    _ ≤ (2*P)*len := Nat.mul_le_mul_right _ pCap
    _ = 2*(P*len) := by ring
    _ ≤ 2*(2*q^10) := Nat.mul_le_mul_left _ pBase
    _ = _ := by ring
  have capsAt {budget actual width : ℕ} (pos : 0 < budget) (fit : actual ≤ budget)
      (actualMass : actual*width = 2*W) (capacity : budget*width ≤ 4*q^10) :
      (M:ℝ)/(4*(budget:ℝ)) ≤ width ∧ (width:ℝ) ≤ 4*(M:ℝ)/budget := by
    have enough : 2*W ≤ budget*width := actualMass.symm.trans_le (Nat.mul_le_mul_right _ fit)
    have lengthCap : budget*width ≤ 4*M := capacity.trans (Nat.mul_le_mul_left _ (small.trans lower))
    have realPos : (0:ℝ) < budget := Nat.cast_pos.mpr pos
    have lowerReal : (M:ℝ) ≤ 4*((budget:ℝ)*width) :=
      by exact_mod_cast upper.trans (Nat.mul_le_mul_left 4 enough)
    have upperReal : (budget:ℝ)*width ≤ 4*(M:ℝ) := by exact_mod_cast lengthCap
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ realPos).mpr ?_⟩
    · convert lowerReal using 1
      ring
    · simpa only [mul_comm (width:ℝ)] using upperReal
  have vBalance : v*(2*deg) = 2*W := by rw [← pairBalance.1]; ring
  have rBalance : (2*r)*len = 2*W := by rw [← pairBalance.2]; ring
  have vScaled : n*(2*deg) ≤ 4*q^10 := by
    rw [show n*(2*deg) = 2*(n*deg) by ring]
    exact (Nat.mul_le_mul_left 2 nScaled).trans_eq (by ring)
  have caps : frozenListCaps n p M rows := by
    simp only [frozenListCaps,degrees,fun i => (lengths i).2]
    exact ⟨fun _ => capsAt hn (vFit.trans nFits) vBalance vScaled,
      fun _ => capsAt hp (rFit.trans pFits) rBalance pScaled⟩
  exact ⟨paths,distinct,valid,half,best,v,vFit.trans nFits,2*r,rFit.trans pFits,rows,unique,present,
    free,exactMass,retain,exactMass ▸ upper,caps⟩

end OnlineReachabilityPreservers
