import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OnlineReachabilityPreservers.BinaryMomentLayerCapacity
import OnlineReachabilityPreservers.PrimeMomentFrozenCleaning

/-! Exact binary moment width at a cutoff one above the even field dimension. -/

namespace OnlineReachabilityPreservers

open Finset

private def parityLayer (e : ℕ) (i : Fin (e+2)) (j : Fin e) : ZMod 2 :=
  if i = Fin.last (e+1) ∨ i = j.castSucc.succ then 1 else 0

private theorem parity_layers_separate_through (e : ℕ) (evenDim : Even e) :
    MomentLayerSeparatingThrough (parityLayer e) (e+1) := by
  classical
  apply (momentLayerSeparatingThrough_iff_even_sums (fun _ => funext fun _ => CharTwo.neg_eq _)).mpr
  intro endpoints present even fits zero
  have matched (j : Fin e) : j.castSucc.succ ∈ endpoints ↔ Fin.last (e+1) ∈ endpoints := by
    have different : j.castSucc.succ ≠ Fin.last (e+1) := by
      intro same
      have values : j.val+1 = e+1 := congrArg Fin.val same
      have room := j.isLt
      omega
    have form (i : Fin (e+2)) : parityLayer e i j =
        (if i = Fin.last (e+1) then 1 else 0)+(if i = j.castSucc.succ then 1 else 0) := by
      by_cases last : i = Fin.last (e+1)
      · subst i
        simp [parityLayer,different.symm]
      · simp [parityLayer,last]
    have atJ := congrFun zero j
    rw [Finset.sum_apply] at atJ
    simp only [form, sum_add_distrib, sum_ite_eq', Pi.zero_apply] at atJ
    by_cases lOn : Fin.last (e+1) ∈ endpoints <;>
      by_cases jOn : j.castSucc.succ ∈ endpoints <;> simp [lOn,jOn] at atJ ⊢
  have interior (i : Fin (e+2)) (nonzero : i ≠ 0) (notLast : i ≠ Fin.last (e+1)) :
      ∃ j : Fin e, j.castSucc.succ = i := by
    have pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => nonzero (Fin.ext h))
    let j : Fin e := ⟨i.val-1,by
      have bound := i.isLt
      have ineq : i.val ≠ e+1 := fun h => notLast (Fin.ext h)
      omega⟩
    exact ⟨j,Fin.ext (by change i.val-1+1 = i.val; omega)⟩
  by_cases lastOn : Fin.last (e+1) ∈ endpoints
  · have allNonzero {i : Fin (e+2)} (nonzero : i ≠ 0) : i ∈ endpoints := by
      by_cases equal : i = Fin.last (e+1)
      · exact equal.symm ▸ lastOn
      obtain ⟨j,rfl⟩ := interior i nonzero equal
      exact (matched j).mpr lastOn
    have includes : (univ.erase (0 : Fin (e+2))) ⊆ endpoints := fun i on =>
      allNonzero (mem_erase.mp on).1
    have count := card_le_card includes
    rw [card_erase_of_mem (mem_univ (0 : Fin (e+2))),card_univ,Fintype.card_fin] at count
    have oddCount : endpoints.card = e+1 := by omega
    obtain ⟨a,ha⟩ := even
    obtain ⟨b,hb⟩ := evenDim
    omega
  · have onlyZero : endpoints ⊆ {0} := by
      intro i on
      apply mem_singleton.mpr
      by_contra nonzero
      have notLast : i ≠ Fin.last (e+1) := fun eq => lastOn (eq ▸ on)
      obtain ⟨j,rfl⟩ := interior i nonzero notLast
      exact lastOn ((matched j).mp on)
    have upper := card_le_card onlyZero
    rw [card_singleton] at upper
    have pos := card_pos.mpr present
    obtain ⟨m,hm⟩ := even
    omega

private theorem parity_field_layers (e : ℕ) (positive : 0<e) (evenDim : Even e) :
    ∃ layer : Fin (e+2) → GaloisField 2 e, MomentLayerSeparatingThrough layer (e+1) := by
  let F := GaloisField 2 e
  have equalRank : Module.finrank (ZMod 2) (Fin e → ZMod 2) = Module.finrank (ZMod 2) F := by
    rw [Module.finrank_pi_fintype,GaloisField.finrank 2 positive.ne']
    simp
  let embed := LinearEquiv.ofFinrankEq (Fin e → ZMod 2) F equalRank
  refine ⟨fun i => embed (parityLayer e i),?_⟩
  intro d fit x ordered selected first apart zero
  apply parity_layers_separate_through e evenDim d fit x ordered selected first apart
  apply embed.injective
  simpa only [map_sum,map_sub,map_zero] using zero

/-- At odd cutoff e+1 with positive even e, a binary field of dimension e
cannot support e+3 layers. The parity check leaves at least a two-dimensional
kernel. Each nonzero kernel vector would omit exactly one coordinate,
so two different nonzero vectors would give a weight-two kernel vector. -/
private theorem not_binary_even_dimension_extra_layer (e : ℕ) (positive : 0<e)
    (evenDim : Even e) (layer : Fin (e+3) → GaloisField 2 e) :
    ¬ MomentLayerSeparatingThrough layer (e+1) := by
  classical
  intro good
  let F := GaloisField 2 e
  let I := Fin (e+3)
  let checksum (i : I) : F × ZMod 2 := (layer i,1)
  let encode : (I → ZMod 2) →ₗ[ZMod 2] F × ZMod 2 :=
    ∑ i, (LinearMap.proj i).smulRight (checksum i)
  let K := LinearMap.ker encode
  let bits (a : K) : Finset I := univ.filter fun i => a.val i ≠ 0
  have twoValues : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have onValue (a : K) (i : I) (on : i ∈ bits a) : a.val i = 1 :=
    (twoValues _).resolve_left (mem_filter.mp on).2
  have offValue (a : K) (i : I) (off : i ∉ bits a) : a.val i = 0 :=
    not_not.mp fun h => off (mem_filter.mpr ⟨mem_univ _, h⟩)
  have valuesInjective : Function.Injective bits := by
    intro a b eq
    apply Subtype.ext
    funext i
    by_cases on : i ∈ bits a
    · rw [onValue a i on, onValue b i (eq ▸ on)]
    · rw [offValue a i on, offValue b i (eq ▸ on)]
  have supportZero (a : K) : (∑ i ∈ bits a, checksum i) = 0 := by
    have vanishes : (∑ i, a.val i • checksum i) = 0 := by
      simpa only [K, encode, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply] using a.property
    rw [← vanishes]
    change (∑ i ∈ univ.filter _, checksum i) = _
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases live : a.val i = 0
    · simp [live]
    · have one := (twoValues (a.val i)).resolve_left live
      simp [one]
  have evenSupport (a : K) : Even (bits a).card := by
    have second := congrArg (AddMonoidHom.snd F (ZMod 2)) (supportZero a)
    rw [map_sum, map_zero] at second
    change (∑ _ ∈ bits a, (1 : ZMod 2)) = 0 at second
    simp only [sum_const,nsmul_one] at second
    exact even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff (ZMod 2) 2 _).mp second)
  have nonzeroSum (a : K) : (∑ i ∈ bits a, layer i) = 0 := by
    have first := congrArg (AddMonoidHom.fst F (ZMod 2)) (supportZero a)
    rw [map_sum, map_zero] at first
    exact first
  have supportNonempty (a : K) (notZero : a ≠ 0) : (bits a).Nonempty := by
    by_contra! h
    apply notZero
    apply valuesInjective
    simpa [bits] using h
  have omitOne (a : K) (notZero : a ≠ 0) : ∃ i : I, (bits a)ᶜ = {i} := by
    have safe := (momentLayerSeparatingThrough_iff_even_sums CharTwo.neg_eq).mp good
    have large : e+1 < (bits a).card := by
      by_contra! small
      exact safe _ (supportNonempty a notZero) (evenSupport a) small (nonzeroSum a)
    have upper := card_le_univ (bits a)
    rw [Fintype.card_fin] at upper
    obtain ⟨m,hm⟩ := evenSupport a
    obtain ⟨r,hr⟩ := evenDim
    have size : (bits a).card = e+2 := by omega
    exact card_eq_one.mp (by rw [card_compl, Fintype.card_fin,size]; omega)
  have same_of_both_nonzero (a b : K) (aNonzero : a ≠ 0) (bNonzero : b ≠ 0) : a = b := by
    obtain ⟨i,iOmitted⟩ := omitOne a aNonzero
    obtain ⟨j,jOmitted⟩ := omitOne b bNonzero
    by_contra different
    have sumNonzero : a+b ≠ 0 := by
      intro zero
      apply different
      apply Subtype.ext
      funext k
      have atK : a.val k + b.val k = 0 := congrArg (fun c : K => c.val k) zero
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left atK
    have few : (bits (a+b)).card ≤ e+1 := by
      have inside : bits (a+b) ⊆ {i,j} := by
        intro k on
        by_contra! h
        simp only [mem_insert,mem_singleton,not_or] at h
        have occurs (S : Finset I) {v : I} (omitted : Sᶜ = {v}) (other : k ≠ v) : k ∈ S := by
          by_contra outside
          have member := mem_compl.mpr outside
          rw [omitted,mem_singleton] at member
          exact other member
        have nz := (mem_filter.mp on).2
        apply nz
        change a.val k + b.val k = 0
        rw [onValue a k (occurs _ iOmitted h.1), onValue b k (occurs _ jOmitted h.2), CharTwo.add_self_eq_zero]
      have small := (card_le_card inside).trans (card_insert_le _ _)
      rw [card_singleton] at small
      omega
    exact (momentLayerSeparatingThrough_iff_even_sums CharTwo.neg_eq).mp good _
      (supportNonempty _ sumNonzero) (evenSupport _) few (nonzeroSum _)
  have smallKernel : Fintype.card K ≤ 2 := by
    let tag (a : K) : Bool := decide (a ≠ 0)
    have injective : Function.Injective tag := by
      intro a b same
      have status : (a ≠ 0) ↔ (b ≠ 0) := decide_eq_decide.mp same
      by_cases aZero : a=0
      · have bZero : b=0 := not_not.mp fun bNZ => status.mpr bNZ aZero
        exact aZero.trans bZero.symm
      · exact same_of_both_nonzero a b aZero (status.mp aZero)
    simpa using Fintype.card_le_of_injective tag injective
  have rankTotal : Module.finrank (ZMod 2) (I → ZMod 2) = e+3 := by
    rw [Module.finrank_pi_fintype]
    simp [I]
  have rankTarget : Module.finrank (ZMod 2) (F × ZMod 2) = e+1 := by
    rw [Module.finrank_prod, GaloisField.finrank 2 positive.ne']
    simp
  have rk := LinearMap.finrank_range_add_finrank_ker encode
  have rangeLe := Submodule.finrank_le encode.range
  rw [rankTotal] at rk
  rw [rankTarget] at rangeLe
  have largeKernel : 2 ≤ Module.finrank (ZMod 2) K := by change _ ≤ Module.finrank (ZMod 2) encode.ker; omega
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at smallKernel
  have impossible := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) largeKernel).trans smallKernel
  omega


/-- At cutoff e+1 for positive even e, exactly e+2 layers are available
over the field of order 2^e. The largest encoding uses zero, a basis
over the prime field, and the sum of the basis. -/
theorem exists_binary_moment_layers_through_dimension_succ_iff
    (e w : ℕ) (positive : 0 < e) (evenDim : Even e) :
    (∃ layer : Fin w → GaloisField 2 e, MomentLayerSeparatingThrough layer (e+1)) ↔ w ≤ e+2 := by
  have restrict {a b : ℕ} (fits : a ≤ b) {layer : Fin b → GaloisField 2 e}
      (good : MomentLayerSeparatingThrough layer (e+1)) :
      MomentLayerSeparatingThrough (layer ∘ Fin.castLE fits) (e+1) := by
    intro d size x ordered selected first apart
    exact good d size (Fin.castLE fits ∘ x)
      ((Fin.castLEOrderEmb fits).strictMono.comp ordered) selected first apart
  constructor
  · rintro ⟨layer,separates⟩
    by_contra! tooMany
    exact not_binary_even_dimension_extra_layer e positive evenDim
      (layer ∘ Fin.castLE tooMany) (restrict tooMany separates)
  · intro fits
    obtain ⟨layer,good⟩ := parity_field_layers e positive evenDim
    exact ⟨layer ∘ Fin.castLE fits,restrict fits good⟩

local notation "Before" => SourceAudit.BeforeIn

/-- At sufficiently large moment rank the same sharp width bound holds
for complete indexed rows with at least two distinct slopes. -/
theorem exists_binary_moment_rows_through_dimension_succ_iff (e w d rank : ℕ)
    (positive : 0 < e) (evenDim : Even e) (two : 2 ≤ rank) (twoSlopes : 2 ≤ d)
    (enough : min (min (e+1) w) d ≤ rank)
    [DecidableEq (GaloisField 2 e)] (slope : Fin d → GaloisField 2 e)
    (injective : Function.Injective slope) :
    (∃ layer : Fin w → GaloisField 2 e,
      BridgeFree (Before (fun i : Fin d × (Fin (rank-1) → GaloisField 2 e) =>
        momentRow layer (slope i.1,i.2))) (e+1)) ↔ w ≤ e+2 := by
  let : Fintype (GaloisField 2 e) := Fintype.ofFinite _
  refine Iff.trans (exists_congr fun layer => ?_) (exists_binary_moment_layers_through_dimension_succ_iff e w positive evenDim)
  exact moment_rows_free_through_iff_layer_test two twoSlopes enough layer slope injective
    (fun i j different => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (injective.ne different.symm)))

/-- The even-dimensional binary encoding realizes regular rectangular
moment rows through every cutoff from two up to e+1. -/
theorem binary_parity_moment_rows (e rank cutoff : ℕ) (positive : 0 < e) (evenDim : Even e)
    (two : 2 ≤ rank) (twoCutoff : 2 ≤ cutoff) (short : cutoff ≤ e+1)
    {layers slopes : ℕ} (long : 2 ≤ layers) (layerRoom : layers ≤ e+2) (slopeRoom : slopes ≤ 2^e)
    (enough : min (min cutoff layers) slopes ≤ rank) :
    let q := 2^e
    let n := layers*q^(rank-1)
    let p := slopes*q^(rank-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      BridgeFree (Before rows) cutoff ∧ (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  let F := GaloisField 2 e
  let : Fintype F := Fintype.ofFinite _
  have card : Fintype.card F = 2^e :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 e positive.ne')
  obtain ⟨layer,good⟩ := (exists_binary_moment_layers_through_dimension_succ_iff e layers positive evenDim).mpr layerRoom
  have checked : MomentLayerSeparatingThrough layer cutoff :=
    fun t fit => good t (fit.trans short)
  let slope (i : Fin slopes) : F := (Fintype.equivFinOfCardEq card).symm (Fin.castLE slopeRoom i)
  have slopeInjective : Function.Injective slope :=
    (Fintype.equivFinOfCardEq card).symm.injective.comp (Fin.castLE_injective slopeRoom)
  exact moment_rectangular_full_rows_with_layer_test _ rank card two long layer twoCutoff checked slope slopeInjective
    (fun i j different => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (slopeInjective.ne different.symm))) enough

/-- The even-dimensional binary block fits both original budgets and
all four original caps when its two dimensions fit. -/
theorem exists_frozen_full_of_binary_parity_moment {n p M e cutoff : ℕ}
    (positive : 0 < e) (evenDim : Even e) (twoCutoff : 2 ≤ cutoff) (short : cutoff ≤ e+1)
    (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ M) (denseP : 8*p ≤ M)
    (layerRoom : frozenLowerWidth M p ≤ e+2) (slopeRoom : frozenLowerWidth M n ≤ 2^e)
    (room : let degree := frozenLowerWidth M n
            let width := frozenLowerWidth M p
            let rank := min (min cutoff width) degree
            let scale := (2^e)^(rank-1)
            width*scale ≤ n ∧ degree*scale ≤ p) :
    ∃ v≤n, ∃ t≤p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i≠[] ∧ (clean i).Nodup) ∧ BridgeFree (Before clean) cutoff ∧
      M≤8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length)≤M ∧ frozenListCaps n p M clean := by
  let degree := frozenLowerWidth M n
  let width := frozenLowerWidth M p
  let rank := min (min cutoff width) degree
  obtain ⟨dTwo,lowerV,upperV⟩ := frozenLowerWidth_bounds hn denseV
  obtain ⟨wTwo,lowerI,upperI⟩ := frozenLowerWidth_bounds hp denseP
  have two : 2 ≤ rank := le_min (le_min twoCutoff wTwo) dTwo
  have wPos : 0 < width := zero_lt_two.trans_le wTwo
  obtain ⟨rows,distinct,valid,free,_,degreeExact,_⟩ :=
    binary_parity_moment_rows e rank cutoff positive evenDim two twoCutoff short wTwo layerRoom slopeRoom le_rfl
  have massFit : width*(degree*(2^e)^(rank-1)) ≤ M :=
    (Nat.mul_le_mul_left width room.2).trans upperI
  exact frozen_of_compatible_regular_path_block rows distinct (fun i => ⟨(valid i).1,(valid i).2.1⟩)
    free (fun i => (valid i).2.2) degreeExact
    (by positivity) (by positivity) wPos room.1 room.2 massFit lowerV lowerI
    (upperV.trans (by omega)) (upperI.trans (by omega))

end OnlineReachabilityPreservers
