import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import OnlineReachabilityPreservers.PrimeMomentFrozenCleaning

/-! Dense slope sets for regular rows that exclude full bridges of every size. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem digit_map_lt_pow {base dimension : ℕ} {digits : Fin dimension → ℕ}
    (fits : ∀ j, digits j < base) : Behrend.map base digits < base ^ dimension := by
  induction dimension with
  | zero => simp
  | succ dimension ih =>
    rw [Behrend.map_succ',pow_succ]
    have tail := ih (digits := digits ∘ Fin.succ) (fun j => fits j.succ)
    calc
      _ < (Behrend.map base (digits ∘ Fin.succ)+1)*base := by
        rw [Nat.add_mul,one_mul]
        exact Nat.add_lt_add_right (fits 0) _ |>.trans_eq (Nat.add_comm _ _)
      _ ≤ _ := Nat.mul_le_mul_right _ tail

private theorem weighted_equal_norm_point_eq {arity dimension : ℕ}
    (weight : Fin arity → ℕ) (point : Fin arity → Fin dimension → ℕ) (center : Fin dimension → ℕ)
    (mean : ∀ j, (∑ i, weight i*point i j) = (∑ i, weight i)*center j)
    (norm : ∀ i, (∑ j, (point i j)^2) = ∑ j, (center j)^2)
    (i : Fin arity) (positive : 0 < weight i) : point i = center := by
  have meanZ (j : Fin dimension) :
      (∑ i, (weight i:ℤ)*(point i j:ℤ)) = (∑ i, (weight i:ℤ))*(center j:ℤ) := by
    exact_mod_cast mean j
  have normsZ (i : Fin arity) : (∑ j, (point i j:ℤ)^2) = ∑ j, (center j:ℤ)^2 := by
    exact_mod_cast norm i
  let variance (i : Fin arity) (j : Fin dimension) := (weight i:ℤ)*((point i j:ℤ)-(center j:ℤ))^2
  have coordinate (j : Fin dimension) :
      (∑ i, variance i j) = (∑ i, (weight i:ℤ)*(point i j:ℤ)^2) -
        (∑ i, (weight i:ℤ))*(center j:ℤ)^2 := calc
    _ = ∑ i, ((weight i:ℤ)*(point i j:ℤ)^2 -
        (2*(center j:ℤ))*((weight i:ℤ)*(point i j:ℤ)) + (center j:ℤ)^2*(weight i:ℤ)) := by
      exact sum_congr rfl fun i _ => by dsimp only [variance]; ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,meanZ]; ring
  have normSum : (∑ j, ∑ i, (weight i:ℤ)*(point i j:ℤ)^2) =
      (∑ i, (weight i:ℤ))*(∑ j, (center j:ℤ)^2) := by
    rw [sum_comm]
    simp_rw [← mul_sum,normsZ]
    rw [sum_mul]
  have zero : (∑ j, ∑ i, variance i j) = 0 := by
    simp_rw [coordinate]
    rw [sum_sub_distrib,← mul_sum,normSum,sub_self]
  have nonnegative (i : Fin arity) (j : Fin dimension) : 0 ≤ variance i j := by
    dsimp only [variance]
    positivity
  funext j
  have coordinateZero := (sum_eq_zero_iff_of_nonneg fun j _ => sum_nonneg fun i _ => nonnegative i j).mp
    zero j (mem_univ _)
  have varianceZero := (sum_eq_zero_iff_of_nonneg fun i _ => nonnegative i j).mp coordinateZero i (mem_univ _)
  have delta := (mul_eq_zero.mp varianceZero).resolve_left (Int.ofNat_ne_zero.mpr positive.ne')
  rw [pow_two,mul_eq_zero] at delta
  have same : (point i j:ℤ) = (center j:ℤ) := sub_eq_zero.mp (delta.elim id id)
  exact_mod_cast same

private theorem sphere_digits_separate {dimension alphabet layers slopes radius : ℕ}
    (point : Fin slopes → Fin dimension → ℕ) (injective : Function.Injective point)
    (onSphere : ∀ i, point i ∈ Behrend.sphere dimension alphabet radius) :
    BoundedMeanSeparatingSlopes layers (fun i => Behrend.map (layers*(alphabet-1)+1) (point i)) := by
  intro arity weight arcs river weightBound mean i positive
  let base := layers*(alphabet-1)+1
  have digit (i : Fin slopes) (j : Fin dimension) : point i j ≤ alphabet-1 :=
    Nat.le_sub_one_of_lt (Behrend.mem_box.mp (Behrend.sphere_subset_box (onSphere i)) j)
  let left := ∑ i, weight i • point (arcs i)
  let right := (∑ i, weight i) • point river
  have leftDigits (j : Fin dimension) : left j < base := by
    simp only [left,Finset.sum_apply,Pi.smul_apply]
    change (∑ i, weight i*point (arcs i) j) < base
    calc
      _ ≤ ∑ i, weight i*(alphabet-1) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (digit _ j)
      _ = (∑ i, weight i)*(alphabet-1) := by rw [sum_mul]
      _ ≤ layers*(alphabet-1) := Nat.mul_le_mul_right _ weightBound
      _ < base := Nat.lt_succ_self _
  have rightDigits (j : Fin dimension) : right j < base := by
    change (∑ i, weight i)*point river j < base
    exact (Nat.mul_le_mul weightBound (digit _ j)).trans_lt (Nat.lt_succ_self _)
  have encodings : Behrend.map base left = Behrend.map base right := by
    simp only [left,right,map_sum,map_nsmul]
    change (∑ i, weight i*Behrend.map base (point (arcs i))) =
      (∑ i, weight i)*Behrend.map base (point river)
    exact mean
  have digitMean (j : Fin dimension) :
      (∑ i, weight i*point (arcs i) j) = (∑ i, weight i)*point river j := by
    have same := congrFun (Behrend.map_injOn leftDigits rightDigits encodings) j
    simp only [left,right,Finset.sum_apply,Pi.smul_apply] at same
    exact same
  have norm (i : Fin slopes) : (∑ j, (point i j)^2) = radius := (mem_filter.mp (onSphere i)).2
  exact injective (weighted_equal_norm_point_eq weight (fun i => point (arcs i)) (point river) digitMean
    (fun i => (norm _).trans (norm _).symm) i positive)

/-- Choose an integer sphere in the digit box and embed the slopes at a
radix large enough to prevent carries in each bridge's weighted mean.
The cardinality premise comes from the number of possible squared norms. -/
theorem behrend_slope_rows_all_free {layers slopes dimension alphabet : ℕ}
    (long : 2 ≤ layers)
    (enough : slopes*(dimension*(alphabet-1)^2+1) ≤ alphabet^dimension) :
    let modulus := ((layers-1)*(alphabet-1)+1)^dimension
    let n := layers*modulus
    let p := slopes*modulus
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ d, IsEmpty (Bridge (Before rows) d)) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  let base := (layers-1)*(alphabet-1)+1
  let bound := Behrend.map base (fun _ : Fin dimension => alphabet-1)
  obtain ⟨radius,_,large⟩ := Behrend.exists_large_sphere_aux dimension alphabet
  let sphere := Behrend.sphere dimension alphabet radius
  have needed : (slopes:ℝ) ≤ ((alphabet^dimension:ℕ):ℝ) / (((dimension*(alphabet-1)^2:ℕ):ℝ)+1) := by
    rw [← Nat.cast_add_one]
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast enough)
  have size : slopes ≤ sphere.card := by
    exact_mod_cast needed.trans large
  let select (i : Fin slopes) : sphere := (Fintype.equivFin sphere).symm
    ⟨i.val,i.isLt.trans_le (by simpa only [Fintype.card_coe] using size)⟩
  let point (i : Fin slopes) : Fin dimension → ℕ := (select i).val
  have onSphere (i : Fin slopes) : point i ∈ sphere := (select i).property
  have pointInjective : Function.Injective point := by
    intro i j same
    have indexEq := (Fintype.equivFin sphere).symm.injective (Subtype.ext same)
    have valEq := congrArg (fun rank : Fin (Fintype.card sphere) => rank.val) indexEq
    exact Fin.ext valEq
  have digit (i : Fin slopes) (j : Fin dimension) : point i j ≤ alphabet-1 :=
    Nat.le_sub_one_of_lt (Behrend.mem_box.mp (Behrend.sphere_subset_box (onSphere i)) j)
  have baseRoom : alphabet-1 < base :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < layers-1)).trans_lt (Nat.lt_succ_self _)
  let slope (i : Fin slopes) := Behrend.map base (point i)
  have injective : Function.Injective slope := fun i j same => pointInjective
    (Behrend.map_injOn (fun k => (digit i k).trans_lt baseRoom) (fun k => (digit j k).trans_lt baseRoom) same)
  have within (i : Fin slopes) : slope i ≤ bound := Behrend.map_monotone base (digit i)
  have room : (layers-1)*bound < base^dimension := by
    have hom : Behrend.map base (fun _ : Fin dimension => (layers-1)*(alphabet-1)) = (layers-1)*bound := by
      change Behrend.map base ((layers-1) • (fun _ : Fin dimension => alphabet-1)) = (layers-1)*bound
      rw [map_nsmul,nsmul_eq_mul]
      rfl
    rw [← hom]
    exact digit_map_lt_pow (fun _ => Nat.lt_succ_self _)
  exact bounded_mean_slope_rows_all_free (base^dimension) long slope injective within room
    (sphere_digits_separate point pointInjective onSphere)

/-- In the dense case the sphere slopes give all four original-average
caps whenever the regular block fits both original budgets. Disjoint
copies give a retained mass between `M/8` and `M`. -/
theorem exists_frozen_full_all_of_behrend_slope_room {n p M dimension alphabet : ℕ}
    (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (enough : frozenLowerWidth M n * (dimension*(alphabet-1)^2+1) ≤ alphabet^dimension)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let modulus := ((width-1)*(alphabet-1)+1)^dimension
            width*modulus ≤ n ∧ degree*modulus ≤ p) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      (∀ d, IsEmpty (Bridge (Before clean) d)) ∧
      M ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  let modulus := ((width-1)*(alphabet-1)+1)^dimension
  obtain ⟨degreeTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨widthTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have degreePos : 0 < degree := zero_lt_two.trans_le degreeTwo
  have widthPos : 0 < width := zero_lt_two.trans_le widthTwo
  have modulusPos : 0 < modulus := by dsimp [modulus]; positivity
  obtain ⟨rows,distinct,valid,allFree,_,degreeExact,_⟩ := behrend_slope_rows_all_free widthTwo enough
  have massFit : width*(degree*modulus) ≤ M := (Nat.mul_le_mul_left width room.2).trans upperI
  have free : BridgeFree (Before rows) (min n p) := fun d _ => allFree d
  obtain ⟨v,vFit,t,tFit,clean,cleanDistinct,cleanValid,cleanFree,retained,upper,caps⟩ :=
    frozen_of_compatible_regular_path_block rows distinct
      (fun i => ⟨(valid i).1,(valid i).2.1⟩) free (fun i => (valid i).2.2) degreeExact
      (by positivity) (by positivity) widthPos room.1 room.2 massFit lowerV lowerI
      (upperV.trans (by omega)) (upperI.trans (by omega))
  exact ⟨v,vFit,t,tFit,clean,cleanDistinct,cleanValid,
    bridgeFree_all_of_cutoff_ge_min cleanFree (min_le_min vFit tFit),retained,upper,caps⟩

end OnlineReachabilityPreservers
