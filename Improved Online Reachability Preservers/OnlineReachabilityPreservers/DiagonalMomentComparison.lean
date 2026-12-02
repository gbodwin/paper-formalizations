import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.Bertrand
import OnlineReachabilityPreservers.AllSizeLiteralFeasibility
import OnlineReachabilityPreservers.DistinctPathBudgets
import OnlineReachabilityPreservers.FullDisjointUnion
import OnlineReachabilityPreservers.OrderedLatticeAsymptoticGap
import OnlineReachabilityPreservers.PrimeMomentFullRows

/-! Compare the literal half maximum and a regular full witness at comparable budgets. -/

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

private theorem literal_full_extend_with_reserve {m n p k : ℕ}
    (rows : Fin m → List (Fin m)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i≠[] ∧ (rows i).Nodup) (free : BridgeFree (Before rows) k)
    (fitsV : m≤n) (fitsP : m≤p) (reserve : p≤(n-m)^2/4) :
    ∃ padded : Fin p → List (Fin n), Function.Injective padded ∧
      (∀ i, padded i≠[] ∧ (padded i).Nodup) ∧ BridgeFree (Before padded) k ∧
      (∑ i, (rows i).length)≤∑ i, (padded i).length := by
  let v := n-m
  let r := p-m
  have capacity : r≤v+max (2*(v-1)) (v^2/4) :=
    le_trans (Nat.sub_le _ _) (reserve.trans
      ((le_max_right _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨spare,spareDistinct,spareValid,spareFree⟩ := literal_full_all_feasible_iff.mpr capacity
  obtain ⟨padded,unique,well,allowed,total⟩ :=
    exists_literal_full_disjoint_union rows spare distinct spareDistinct valid spareValid
      free (fun d _ => spareFree d)
  have witness : ∃ padded : Fin (m+r) → List (Fin (m+v)), Function.Injective padded ∧
      (∀ i, padded i≠[] ∧ (padded i).Nodup) ∧ BridgeFree (Before padded) k ∧
      (∑ i, (rows i).length)≤∑ i, (padded i).length :=
    ⟨padded,unique,well,allowed,total ▸ Nat.le_add_right _ _⟩
  have vertices : m+v=n := Nat.add_sub_of_le fitsV
  have labels : m+r=p := Nat.add_sub_of_le fitsP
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

end OnlineReachabilityPreservers
