import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import OnlineReachabilityPreservers.PrimeMomentFrozenCleaning

/-! Odd-power layer encodings for bounded full bridge exclusion. -/

namespace OnlineReachabilityPreservers

open Finset

/-- Fewer than 2r+1 distinct points in characteristic two cannot have
even positive cardinality and zero sums at all r initial odd powers. -/
private theorem false_of_vanishing_odd_power_sums {F : Type*} [Field F] [CharP F 2]
    {r : ℕ} (points : Finset F) (present : points.Nonempty) (even : Even points.card)
    (fits : points.card ≤ 2*r)
    (oddMoments : ∀ j<r, (∑ x ∈ points, x^(2*j+1)) = 0) : False := by
  classical
  have all (j : ℕ) (small : j < points.card) : (∑ x ∈ points, x^j)=0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases empty : j=0
      · subst j
        simp only [pow_zero,sum_const,nsmul_one]
        exact (CharP.cast_eq_zero_iff F 2 _).mpr (by
          obtain ⟨m,mass⟩ := even
          exact ⟨m,by omega⟩)
      by_cases odd : j%2=1
      · have exponent : j=2*(j/2)+1 := by omega
        have fits' : j/2<r := by omega
        simpa only [← exponent] using oddMoments (j/2) fits'
      · have residue : j%2=0 := by omega
        have exponent : (j/2)*2=j := by omega
        have smaller : j/2<j := by omega
        calc
          (∑ x ∈ points, x^j) = ∑ x ∈ points, (x^(j/2))^2 := by
            simp only [← pow_mul,exponent]
          _ = (∑ x ∈ points, x^(j/2))^2 := (CharTwo.sum_sq points _).symm
          _ = 0 := by rw [ih _ smaller (smaller.trans small),zero_pow (by decide)]
  let S := {x : F // x ∈ points}
  let enumerate := (Fintype.equivFin S).symm
  let values (j : Fin (Fintype.card S)) := (enumerate j).val
  have injective : Function.Injective values := Subtype.val_injective.comp enumerate.injective
  have moments (i : Fin (Fintype.card S)) : (∑ j, (1:F)*values j^i.val) = 0 := by
    have small : i.val<points.card := i.isLt.trans_le (by rw [Fintype.card_coe])
    simp only [one_mul]
    exact (Equiv.sum_comp enumerate (fun v => v.val^i.val)).trans
      ((Finset.sum_coe_sort points _).trans (all i.val small))
  have eq := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero injective moments
  obtain ⟨x,on⟩ := present
  exact one_ne_zero (congrFun eq (Fintype.equivFin S ⟨x,on⟩))

/-- The first r odd powers separate the nonconsecutive selected intervals
of every bridge with at most 2r+1 vertices in characteristic two. -/
theorem odd_power_layers_separate_through {F : Type*} [Field F] [CharP F 2] {layers r : ℕ}
    (parameter : Fin layers → F) (injective : Function.Injective parameter) :
    MomentLayerSeparatingThrough (fun t (j : Fin r) => (parameter t)^(2*j.val+1)) (2*r+1) := by
  classical
  intro d size x increasing selected first nonconsecutive zero
  have cannot {i j : Fin (d+1)} (onI : i ∈ selected) (onJ : j ∈ selected)
      (next : j.val = i.val+1) : False := by
    let slot : Fin d := ⟨i.val,by have room := j.isLt; omega⟩
    have start : slot.castSucc = i := Fin.ext rfl
    have finish : slot.succ = j := Fin.ext next.symm
    exact nonconsecutive slot (start.symm ▸ onI) (finish.symm ▸ onJ)
  let pairSlot (i : selected) : Fin r := ⟨i.val.val/2,by
    have room := i.val.isLt
    omega⟩
  have pairsDistinct : Function.Injective pairSlot := by
    intro i j same
    have halves : i.val.val/2 = j.val.val/2 := congrArg Fin.val same
    apply Subtype.ext
    apply Fin.ext
    have ordered : i.val.val = j.val.val ∨ i.val.val+1 = j.val.val ∨ j.val.val+1 = i.val.val := by omega
    rcases ordered with same | next | prev
    · exact same
    · exact (cannot i.property j.property next.symm).elim
    · exact (cannot j.property i.property prev.symm).elim
  have few : selected.card≤r := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ pairsDistinct
  let endpoint (i : selected × Bool) : Fin (d+2) :=
    if i.2 then i.1.val.succ else i.1.val.castSucc
  have different : Function.Injective endpoint := by
    rintro ⟨i,a⟩ ⟨j,b⟩ equal
    cases a <;> cases b
    · have same : i.val.val = j.val.val := congrArg (fun z : Fin (d+2) => z.val) equal
      exact Prod.ext (Subtype.ext (Fin.ext same)) rfl
    · have next : i.val.val = j.val.val+1 := congrArg (fun z : Fin (d+2) => z.val) equal
      exact (cannot j.property i.property next).elim
    · have next : j.val.val = i.val.val+1 := (congrArg (fun z : Fin (d+2) => z.val) equal).symm
      exact (cannot i.property j.property next).elim
    · have same : i.val.val+1 = j.val.val+1 := congrArg (fun z : Fin (d+2) => z.val) equal
      exact Prod.ext (Subtype.ext (Fin.ext (Nat.succ.inj same))) rfl
  let values : selected × Bool ↪ F :=
    ⟨parameter ∘ x ∘ endpoint, injective.comp (increasing.injective.comp different)⟩
  let points := univ.map values
  have cardinality : points.card = selected.card*2 := by
    simp [points,Fintype.card_prod]
  have nonempty : points.Nonempty := by
    refine ⟨values (⟨0,first⟩,false),?_⟩
    exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have even : Even points.card := by
    rw [cardinality]
    exact ⟨selected.card,by omega⟩
  apply false_of_vanishing_odd_power_sums (r := r) points nonempty even
    (by rw [cardinality]; omega)
  intro j jFit
  let coordinate : Fin r := ⟨j,jFit⟩
  have atCoordinate := congrArg (fun f : Fin r → F => f coordinate) zero
  change (∑ i ∈ selected, ((fun j : Fin r => (parameter (x i.succ))^(2*j.val+1)) -
    (fun j : Fin r => (parameter (x i.castSucc))^(2*j.val+1)))) coordinate = 0 at atCoordinate
  rw [Finset.sum_apply] at atCoordinate
  have vanishes :
      (∑ i ∈ selected, ((parameter (x i.succ))^(2*j+1) -
        (parameter (x i.castSucc))^(2*j+1))) = 0 := by
    simpa only [Pi.sub_apply,coordinate] using atCoordinate
  dsimp only [points]
  rw [sum_map,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  let f (i : Fin (d+1)) :=
    (parameter (x i.succ))^(2*j+1)+(parameter (x i.castSucc))^(2*j+1)
  change (∑ i : selected, f i.val) = 0
  rw [Finset.sum_coe_sort selected f]
  simpa only [f,sub_eq_add_neg,CharTwo.neg_eq] using vanishes

local notation "Before" => SourceAudit.BeforeIn

/-- With r odd-power coordinates, the field of order 2^(r*e) supports
2^e layers through any cutoff at most 2r+1. -/
theorem binary_odd_moment_rows (e r k cutoff : ℕ) (positive : 0<e) (two : 2≤k)
    (twoCutoff : 2≤cutoff) (short : cutoff≤2*r+1)
    {layers slopes : ℕ} (long : 2≤layers) (layerRoom : layers≤2^e) (slopeRoom : slopes≤2^(r*e))
    (enough : min (min cutoff layers) slopes≤k) :
    let q := 2^(r*e)
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      BridgeFree (Before rows) cutoff ∧ (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  let F := GaloisField 2 e
  let K := GaloisField 2 (r*e)
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  have rankPositive : 0<r := by omega
  have extensionPositive : 0<r*e := Nat.mul_pos rankPositive positive
  have cardF : Fintype.card F = 2^e := (Nat.card_eq_fintype_card).symm.trans (GaloisField.card 2 e positive.ne')
  have cardK : Fintype.card K = 2^(r*e) :=
    (Nat.card_eq_fintype_card).symm.trans (GaloisField.card 2 _ extensionPositive.ne')
  have rankF : Module.finrank (ZMod 2) F = e := GaloisField.finrank 2 positive.ne'
  have rankK : Module.finrank (ZMod 2) K = r*e := GaloisField.finrank 2 extensionPositive.ne'
  have equalRank : Module.finrank (ZMod 2) (Fin r → F) = Module.finrank (ZMod 2) K := by
    rw [Module.finrank_pi_fintype,rankK]
    simp [rankF]
  let embed := LinearEquiv.ofFinrankEq (Fin r → F) K equalRank
  let parameter (i : Fin layers) : F := (Fintype.equivFinOfCardEq cardF).symm (Fin.castLE layerRoom i)
  have parameterInjective : Function.Injective parameter :=
    (Fintype.equivFinOfCardEq cardF).symm.injective.comp (Fin.castLE_injective layerRoom)
  let layer (i : Fin layers) : K := embed (fun j => (parameter i)^(2*j.val+1))
  have checked : MomentLayerSeparatingThrough layer cutoff := by
    intro t fit x increasing selected first nonconsecutive zero
    apply odd_power_layers_separate_through parameter parameterInjective t (fit.trans short) x increasing
      selected first nonconsecutive
    apply embed.injective
    simpa only [map_sum,map_sub,map_zero,layer] using zero
  let slope (i : Fin slopes) : K := (Fintype.equivFinOfCardEq cardK).symm (Fin.castLE slopeRoom i)
  have slopeInjective : Function.Injective slope :=
    (Fintype.equivFinOfCardEq cardK).symm.injective.comp (Fin.castLE_injective slopeRoom)
  exact moment_rectangular_full_rows_with_layer_test _ k cardK two long layer twoCutoff checked slope slopeInjective
    (fun i j different => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (slopeInjective.ne different.symm))) enough

/-- The odd-power block through its allowed cutoff gives both
original budgets and all four original-average caps. -/
theorem exists_frozen_full_of_binary_odd_moment {n p M e r cutoff : ℕ}
    (positive : 0 < e) (twoCutoff : 2 ≤ cutoff) (short : cutoff ≤ 2*r+1)
    (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (layerRoom : frozenLowerWidth M p ≤ 2^e) (slopeRoom : frozenLowerWidth M n ≤ 2^(r*e))
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let rank := min (min cutoff width) degree
            let scale := (2^(r*e))^(rank-1)
            width*scale≤n ∧ degree*scale≤p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  let rank := min (min cutoff width) degree
  obtain ⟨dTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨wTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have two : 2≤rank := le_min (le_min twoCutoff wTwo) dTwo
  have wPos : 0<width := zero_lt_two.trans_le wTwo
  obtain ⟨rows,distinct,valid,free,_,degreeExact,_⟩ :=
    binary_odd_moment_rows e r rank cutoff positive two twoCutoff short wTwo layerRoom slopeRoom le_rfl
  have massFit : width*(degree*(2^(r*e))^(rank-1))≤M :=
    (Nat.mul_le_mul_left width room.2).trans upperI
  exact frozen_of_compatible_regular_path_block rows distinct (fun i => ⟨(valid i).1,(valid i).2.1⟩)
    free (fun i => (valid i).2.2) degreeExact
    (by positivity) (by positivity) wPos room.1 room.2 massFit lowerV lowerI
    (upperV.trans (by omega)) (upperI.trans (by omega))

end OnlineReachabilityPreservers
