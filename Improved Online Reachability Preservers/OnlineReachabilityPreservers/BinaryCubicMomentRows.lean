import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import OnlineReachabilityPreservers.PrimeMomentFrozenCleaning

/-! A bounded layer encoding for full bridge exclusion through size five. -/

namespace OnlineReachabilityPreservers

private theorem binary_cube_four_point_obstruction {F : Type*} [Field F] [CharP F 2]
    {a b c d : F} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (linear : a+b+c+d = 0) (cubic : a^3+b^3+c^3+d^3 = 0) : False := by
  have dEq : d = a+b+c := by
    calc
      d = (a+b+c+d)+(a+b+c) := by
        rw [add_comm (a+b+c) d,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      _ = a+b+c := by rw [linear,zero_add]
  rw [dEq] at cubic
  have factor : (a+b)*(a+c)*(b+c) = 0 := by
    linear_combination cubic -
      (a^3+b^3+c^3+a^2*b+a^2*c+a*b^2+a*c^2+b^2*c+b*c^2+2*a*b*c) *
      (CharTwo.two_eq_zero : (2:F)=0)
  have sumNe {x y : F} (different : x ≠ y) : x+y ≠ 0 := by
    intro zero
    apply different
    calc
      x = (x+y)+y := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      _ = y := by rw [zero,zero_add]
  exact mul_ne_zero (mul_ne_zero (sumNe ab) (sumNe ac)) (sumNe bc) factor

/-- The binary cubic graph prevents two forward differences from cancelling
when the four field parameters are distinct. -/
private theorem binary_cube_difference_ne_zero {F : Type*} [Field F] [CharP F 2]
    {a b c d : F} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ((b,b^3) - (a,a^3)) + ((d,d^3) - (c,c^3)) ≠ (0 : F × F) := by
  intro zero
  have first := congrArg Prod.fst zero
  have second := congrArg Prod.snd zero
  change b-a+(d-c)=0 at first
  change b^3-a^3+(d^3-c^3)=0 at second
  exact binary_cube_four_point_obstruction ab ac bc
    (by simpa only [sub_eq_add_neg,CharTwo.neg_eq,add_assoc,add_left_comm,add_comm] using first)
    (by simpa only [sub_eq_add_neg,CharTwo.neg_eq,add_assoc,add_left_comm,add_comm] using second)

open Finset
local notation "Before" => SourceAudit.BeforeIn

private theorem layer_separates_through_five_of_differences {R : Type*} [AddCommGroup R] {layers : ℕ}
    (layer : Fin layers → R) (injective : Function.Injective layer)
    (separate : ∀ {a b c d}, a<b → b<c → c<d →
      (layer b-layer a)+(layer d-layer c) ≠ 0) :
    MomentLayerSeparatingThrough layer 5 := by
  intro d size x ordered selected first nonconsecutive
  have short : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases short with rfl | rfl | rfl | rfl
  · have shape : selected = {0} := by
      ext i
      fin_cases i
      simpa using first
    rw [shape,sum_singleton]
    exact sub_ne_zero.mpr (injective.ne (ordered (by decide : (0:Fin 2)<1)).ne')
  · have noNext : (1:Fin 2) ∉ selected := nonconsecutive 0 first
    have shape : selected = {0} := by
      ext i
      fin_cases i <;> simp_all
    rw [shape,sum_singleton]
    exact sub_ne_zero.mpr (injective.ne (ordered (by decide : (0:Fin 3)<1)).ne')
  · have noNext : (1:Fin 3) ∉ selected := nonconsecutive 0 first
    by_cases last : (2:Fin 3)∈selected
    · have shape : selected = {0,2} := by
        ext i
        fin_cases i <;> simp_all
      rw [shape,sum_pair (by decide : (0:Fin 3) ≠ 2)]
      exact separate (ordered (by decide : (0:Fin 4)<1)) (ordered (by decide : (1:Fin 4)<2))
        (ordered (by decide : (2:Fin 4)<3))
    · have shape : selected = {0} := by
        ext i
        fin_cases i <;> simp_all
      rw [shape,sum_singleton]
      exact sub_ne_zero.mpr (injective.ne (ordered (by decide : (0:Fin 4)<1)).ne')

  · have noNext : (1:Fin 4) ∉ selected := nonconsecutive 0 first
    by_cases third : (2:Fin 4) ∈ selected
    · have noLast : (3:Fin 4) ∉ selected := nonconsecutive (2:Fin 3) third
      have shape : selected = {0,2} := by
        ext i
        fin_cases i <;> simp_all
      rw [shape,sum_pair (by decide : (0:Fin 4) ≠ 2)]
      exact separate (ordered (by decide : (0:Fin 5)<1)) (ordered (by decide : (1:Fin 5)<2))
        (ordered (by decide : (2:Fin 5)<3))
    · by_cases last : (3:Fin 4) ∈ selected
      · have shape : selected = {0,3} := by
          ext i
          fin_cases i <;> simp_all
        rw [shape,sum_pair (by decide : (0:Fin 4) ≠ 3)]
        exact separate (ordered (by decide : (0:Fin 5)<1)) (ordered (by decide : (1:Fin 5)<3))
          (ordered (by decide : (3:Fin 5)<4))
      · have shape : selected = {0} := by
          ext i
          fin_cases i <;> simp_all
        rw [shape,sum_singleton]
        exact sub_ne_zero.mpr (injective.ne (ordered (by decide : (0:Fin 5)<1)).ne')

/-- The binary cubic graph in a two-dimensional coordinate representation
of the larger field allows full exclusion through any cutoff up to five. -/
theorem binary_cubic_moment_rows (e k cutoff : ℕ) (positive : 0<e) (two : 2≤k)
    (twoCutoff : 2≤cutoff) (short : cutoff≤5)
    {layers slopes : ℕ} (long : 2≤layers) (layerRoom : layers≤2^e) (slopeRoom : slopes≤2^(2*e))
    (enough : min (min cutoff layers) slopes≤k) :
    let q := 2^(2*e)
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      BridgeFree (Before rows) cutoff ∧ (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  let F := GaloisField 2 e
  let K := GaloisField 2 (2*e)
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  have p2 : 0<2*e := by omega
  have cardF : Fintype.card F = 2^e := (Nat.card_eq_fintype_card).symm.trans (GaloisField.card 2 e positive.ne')
  have cardK : Fintype.card K = 2^(2*e) := (Nat.card_eq_fintype_card).symm.trans (GaloisField.card 2 _ p2.ne')
  have rankF : Module.finrank (ZMod 2) F = e := GaloisField.finrank 2 positive.ne'
  have rankK : Module.finrank (ZMod 2) K = 2*e := GaloisField.finrank 2 p2.ne'
  have equalRank : Module.finrank (ZMod 2) (F×F) = Module.finrank (ZMod 2) K := by
    rw [Module.finrank_prod,rankF,rankK]
    omega
  let embed := LinearEquiv.ofFinrankEq (F×F) K equalRank
  let parameter (i : Fin layers) : F := (Fintype.equivFinOfCardEq cardF).symm (Fin.castLE layerRoom i)
  have parameterInjective : Function.Injective parameter :=
    (Fintype.equivFinOfCardEq cardF).symm.injective.comp (Fin.castLE_injective layerRoom)
  let layer (i : Fin layers) : K := embed (parameter i,(parameter i)^3)
  have layerInjective : Function.Injective layer := fun _ _ h => parameterInjective (congrArg Prod.fst (embed.injective h))
  have separate {a b c d : Fin layers} (ab : a<b) (bc : b<c) (_ : c<d) :
      (layer b-layer a)+(layer d-layer c) ≠ 0 := by
    intro zero
    apply binary_cube_difference_ne_zero (F := F) (parameterInjective.ne ab.ne)
      (parameterInjective.ne (ab.trans bc).ne) (parameterInjective.ne bc.ne) (d := parameter d)
    apply embed.injective
    simpa only [map_add,map_sub,map_zero,layer] using zero
  let slope (i : Fin slopes) : K := (Fintype.equivFinOfCardEq cardK).symm (Fin.castLE slopeRoom i)
  have slopeInjective : Function.Injective slope :=
    (Fintype.equivFinOfCardEq cardK).symm.injective.comp (Fin.castLE_injective slopeRoom)
  have checked : MomentLayerSeparatingThrough layer cutoff :=
    fun d fits => layer_separates_through_five_of_differences layer layerInjective separate d (fits.trans short)
  exact moment_rectangular_full_rows_with_layer_test _ k cardK two long layer twoCutoff checked slope slopeInjective
    (fun i j different => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (slopeInjective.ne different.symm))) enough

/-- The binary cubic block through a cutoff of at most five gives both
original budgets and all four original-average caps. -/
theorem exists_frozen_full_of_binary_cubic_moment {n p M e cutoff : ℕ}
    (positive : 0 < e) (twoCutoff : 2 ≤ cutoff) (short : cutoff ≤ 5) (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (layerRoom : frozenLowerWidth M p ≤ 2^e) (slopeRoom : frozenLowerWidth M n ≤ 2^(2*e))
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let rank := min (min cutoff width) degree
            let scale := (2^(2*e))^(rank-1)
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
    binary_cubic_moment_rows e rank cutoff positive two twoCutoff short wTwo layerRoom slopeRoom le_rfl
  have massFit : width*(degree*(2^(2*e))^(rank-1))≤M :=
    (Nat.mul_le_mul_left width room.2).trans upperI
  exact frozen_of_compatible_regular_path_block rows distinct (fun i => ⟨(valid i).1,(valid i).2.1⟩)
    free (fun i => (valid i).2.2) degreeExact
    (by positivity) (by positivity) wPos room.1 room.2 massFit lowerV lowerI
    (upperV.trans (by omega)) (upperI.trans (by omega))

end OnlineReachabilityPreservers
