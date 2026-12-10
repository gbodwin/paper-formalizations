import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.OrderedLatticeAsymptoticGap
import OnlineReachabilityPreservers.PrimeMomentFullRows
import OnlineReachabilityPreservers.QuadraticThreeRows

/-! Compare the literal half maximum and regular full witnesses at comparable and quadratic-scale budgets. -/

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

private theorem quadratic_dyadic_budget_scale {a b A : ℕ}
    (bLarge : 2 ≤ b) (order : b ≤ a) (Apos : 0 < A)
    (below : b^5 ≤ A*a^4) (above : a^4 ≤ A*b^5) :
    ∃ e : ℕ, let q := 2^e
      2*q^4 ≤ b ∧ 2*q^5 ≤ a ∧ b ≤ (128*A)*q^4 ∧ a ≤ (128*A)*q^5 := by
  let u := Nat.log 16 (b/2)
  let v := Nat.log 32 (a/2)
  let e := min u v
  let q := 2^e
  have bPos : 0 < b/2 := by omega
  have aPos : 0 < a/2 := by omega
  have qFour : q^4 = 16^e := by dsimp [q]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have qFive : q^5 = 32^e := by dsimp [q]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have fourFit : q^4 ≤ b/2 := by
    rw [qFour]
    exact (Nat.pow_le_pow_right (by decide) (min_le_left u v)).trans
      (Nat.pow_log_le_self 16 bPos.ne')
  have fiveFit : q^5 ≤ a/2 := by
    rw [qFive]
    exact (Nat.pow_le_pow_right (by decide) (min_le_right u v)).trans
      (Nat.pow_log_le_self 32 aPos.ne')
  have twoFour : 2*q^4 ≤ b := by omega
  have twoFive : 2*q^5 ≤ a := by omega
  have scaleConstant : 64 ≤ 128*A := by omega
  have aPower : A*32^5 ≤ (128*A)^4 := calc
    _ ≤ A^4*32^5 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ ≤ A^4*128^4 := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ring
  have bPower : A*64^4 ≤ (128*A)^5 := calc
    _ ≤ A^5*64^4 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ ≤ A^5*128^5 := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ring
  refine ⟨e, twoFour, twoFive, ?_⟩
  rcases le_total u v with uSmall | vSmall
  · have bound : b/2 < 16 * q^4 := by
      rw [qFour, show e = u from min_eq_left uSmall, mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have bBound : b ≤ 32*q^4 := by omega
    have aBound : a^4 ≤ ((128*A)*q^5)^4 := calc
      _ ≤ A*b^5 := above
      _ ≤ A*(32*q^4)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bBound 5)
      _ = (A*32^5)*q^20 := by ring
      _ ≤ (128*A)^4*q^20 := Nat.mul_le_mul_right _ aPower
      _ = _ := by ring
    exact ⟨bBound.trans (Nat.mul_le_mul_right _ (by omega)), (Nat.pow_le_pow_iff_left (by decide)).mp aBound⟩
  · have bound : a/2 < 32 * q^5 := by
      rw [qFive, show e = v from min_eq_right vSmall, mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have aBound : a ≤ 64*q^5 := by omega
    have bBound : b^5 ≤ ((128*A)*q^4)^5 := calc
      _ ≤ A*a^4 := below
      _ ≤ A*(64*q^5)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aBound 4)
      _ = (A*64^4)*q^20 := by ring
      _ ≤ (128*A)^5*q^20 := Nat.mul_le_mul_right _ bPower
      _ = _ := by ring
    exact ⟨(Nat.pow_le_pow_iff_left (by decide)).mp bBound, aBound.trans (Nat.mul_le_mul_right _ scaleConstant)⟩

private theorem half_three_mass_at_quadratic_scale {n p q B : ℕ}
    (qPos : 0 < q) (Bpos : 0 < B)
    (small : min n p ≤ B*q^4) (large : max n p ≤ B*q^5)
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 3) :
    (∑ i, (rows i).length) ≤ 16*B^2*q^6 := by
  have prod : n*p ≤ (B*q^4)*(B*q^5) := by
    rcases le_total n p with le | gt
    · rw [min_eq_left le] at small
      rw [max_eq_right le] at large
      exact Nat.mul_le_mul small large
    · rw [min_eq_right gt] at small
      rw [Nat.mul_comm n p]
      exact Nat.mul_le_mul small (by rwa [max_eq_left gt] at large)
  rcases half_three_mass_cubic_or_linear rows simple half le_rfl with linear | cubic
  · have cap : 8*(n+p) ≤ 16*B^2*q^6 := calc
      _ ≤ 8*(B*q^5+B*q^5) := Nat.mul_le_mul_left _
        (Nat.add_le_add ((le_max_left _ _).trans large) ((le_max_right _ _).trans large))
      _ = 16*(B*q^5) := by ring
      _ ≤ 16*(B^2*q^6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_right qPos (by decide)))
      _ = _ := by ring
    exact linear.trans cap
  · apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
    calc
      _ ≤ 1024*(n*p)^2 := cubic
      _ ≤ 1024*((B*q^4)*(B*q^5))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left prod _)
      _ = (1024*B^4)*q^18 := by ring
      _ ≤ (16^3*B^6)*q^18 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right Bpos (by decide)))
      _ = _ := by ring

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
  let a := max n p
  let b := min n p
  let B := 128*A
  have Bpos : 0 < B := by positivity
  have Blarge : 1 ≤ 4*B := by omega
  obtain ⟨half, distinct, valid, free, best, dense, _⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp eligible
  refine ⟨half, distinct, valid, free, best, ?_⟩
  have smallWitness (mass : (∑ i, (half i).length) ≤ 16*B^2*(4*B)^2) :
      ∃ v ≤ n, ∃ r ≤ p, ∃ full : Fin r → List (Fin v), Function.Injective full ∧
        (∀ i, full i ≠ [] ∧ (full i).Nodup) ∧ BridgeFree (Before full) 3 ∧
        listOutputAverageCaps full ∧ (∑ i, (full i).length) ≤ ∑ i, (half i).length ∧
        (∑ i, (half i).length) ≤ 16*B^2*(4*B)^2*(∑ i, (full i).length) := by
    obtain ⟨unique, present, allowed, count⟩ := diagonal_singletons 1 3
    refine ⟨1, hn, 1, hp, (fun i => [i]), unique, present, allowed, diagonal_singletons_caps (by decide), ?_, ?_⟩
    · rw [count]
      exact hn.trans_le dense
    · simpa only [count, Nat.mul_one] using mass
  by_cases bLarge : 2 ≤ b
  · obtain ⟨e, smallFit, largeFit, smallBound, largeBound⟩ :=
      quadratic_dyadic_budget_scale bLarge (min_le_max (a := n) (b := p)) Apos below above
    let q := 2^e
    have qPos : 0 < q := by positivity
    have massBound := half_three_mass_at_quadratic_scale qPos Bpos smallBound largeBound half
      (fun i => (valid i).2) free
    by_cases qLarge : 4*B ≤ q^3
    · have ePos : e ≠ 0 := by
        intro zero
        have eq : q = 1 := by simp [q,zero]
        rw [eq, one_pow] at qLarge
        omega
      let : Fact (Nat.Prime 2) := ⟨by decide⟩
      let K := GaloisField 2 e
      let : Fintype K := Fintype.ofFinite K
      have card : Fintype.card K = q := (Nat.card_eq_fintype_card).symm.trans (GaloisField.card 2 e ePos)
      have powerOrder : q^4 ≤ q^5 := Nat.pow_le_pow_right qPos (by decide)
      obtain ⟨v, r, len, degree, shape, vFit, rFit, left, lenPos, product⟩ : ∃ v r len degree : ℕ,
          ((v = q^4 ∧ r = q^5 ∧ len = q ∧ degree = q^2) ∨
            (v = q^5 ∧ r = q^4 ∧ len = q^2 ∧ degree = q)) ∧
          2*v ≤ n ∧ r ≤ p ∧ q^4 ≤ v ∧ 0 < len ∧ r*len = q^6 := by
        rcases le_total n p with order | order
        · exact ⟨q^4, q^5, q, q^2, Or.inl ⟨rfl,rfl,rfl,rfl⟩,
            by simpa [b,min_eq_left order] using smallFit,
            (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (by simpa [a,max_eq_right order] using largeFit),
            le_rfl, qPos, by ring⟩
        · exact ⟨q^5, q^4, q^2, q, Or.inr ⟨rfl,rfl,rfl,rfl⟩,
            by simpa [a,max_eq_left order] using largeFit,
            (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (by simpa [b,min_eq_right order] using smallFit),
            powerOrder, by positivity, by ring⟩
      have verticesFit : v ≤ n := by omega
      have room : q^4 ≤ n-v := by omega
      have reserve : p ≤ (n-v)^2/4 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
        calc
          p*4 ≤ (B*q^5)*4 := Nat.mul_le_mul_right _ ((le_max_right _ _).trans largeBound)
          _ = (4*B)*q^5 := by ring
          _ ≤ q^3*q^5 := Nat.mul_le_mul_right _ qLarge
          _ = (q^4)^2 := by ring
          _ ≤ (n-v)^2 := Nat.pow_le_pow_left room _
      obtain ⟨rows, unique, sizes, allowed, mass, _, caps⟩ :=
        quadratic_full_three_rows K (n := v) (p := r) (length := len) (degree := degree)
          (by dsimp only; rwa [card])
      have present (i : Fin r) : rows i ≠ [] ∧ (rows i).Nodup :=
        ⟨List.length_pos_iff.mp ((sizes i).2.symm ▸ lenPos), (sizes i).1⟩
      obtain ⟨padded, uniquePadded, validPadded, allowedPadded, paddedMass⟩ :=
        literal_full_extend_with_reserve rows unique present allowed verticesFit rFit reserve
      refine ⟨v, verticesFit, r, rFit, rows, unique, present, allowed, caps,
        paddedMass.trans (best padded uniquePadded validPadded allowedPadded.halfFree), ?_⟩
      rw [mass,product]
      exact massBound.trans (by
        change 16*B^2*q^6 ≤ 16*B^2*(4*B)^2*q^6
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))
    · have smallMass : q^6 ≤ (4*B)^2 := by
        calc
          _ = (q^3)^2 := by ring
          _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_of_not_ge qLarge)) 2
      exact smallWitness (massBound.trans (Nat.mul_le_mul_left _ smallMass))
  · have bOne : b = 1 := by have positive := lt_min hn hp; dsimp [b] at *; omega
    have aBound : a ≤ A := by
      have power : a^4 ≤ A*b^5 := above
      rw [bOne, one_pow, Nat.mul_one] at power
      exact (Nat.le_self_pow (by decide : 4 ≠ 0) a).trans power
    have small : min n p ≤ B*1^4 := by simp [← show b = min n p from rfl,bOne]; omega
    have large : max n p ≤ B*1^5 := by simp [← show a = max n p from rfl]; dsimp [B]; omega
    apply smallWitness
    exact (half_three_mass_at_quadratic_scale (q := 1) (by decide) Bpos small large half
      (fun i => (valid i).2) free).trans (by
        simp only [one_pow, Nat.mul_one]
        exact Nat.le_mul_of_pos_right _ (by positivity))

end OnlineReachabilityPreservers
