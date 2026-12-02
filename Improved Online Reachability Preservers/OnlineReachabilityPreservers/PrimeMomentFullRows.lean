import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import OnlineReachabilityPreservers.LocalAverageCleaning

/-! Regular full-bridge-free rows through a prescribed cutoff. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

private abbrev MomentVertex (R : Type*) (layers k : ℕ) := Fin layers × (Fin (k-1) → R)
private abbrev MomentLine (R : Type*) (k : ℕ) := R × (Fin (k-1) → R)

private def momentPoint {R : Type*} [CommRing R] {layers k : ℕ}
    (layer : Fin layers → R) (line : MomentLine R k) (x : Fin layers) : MomentVertex R layers k :=
  (x,fun slot => line.2 slot+line.1^(slot.val+1)*layer x)
/-- The ordered moment row indexed by one slope and its intercept tuple. -/
def momentRow {R : Type*} [CommRing R] {layers k : ℕ}
    (layer : Fin layers → R) (line : R × (Fin (k-1) → R)) : List (Fin layers × (Fin (k-1) → R)) :=
  List.ofFn (momentPoint layer line)

private theorem momentRow_simple {R : Type*} [CommRing R] {layers k : ℕ}
    (layer : Fin layers → R) (line : MomentLine R k) : (momentRow layer line).Nodup :=
  List.nodup_ofFn.mpr fun _ _ same => congrArg Prod.fst same

private theorem on_momentRow {R : Type*} [CommRing R] {layers k : ℕ}
    {layer : Fin layers → R} {line : MomentLine R k} {v : MomentVertex R layers k} :
    v ∈ momentRow layer line ↔ momentPoint layer line v.1 = v := by
  rw [momentRow,List.mem_ofFn]
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro same
    exact ⟨v.1,same⟩

private theorem idxOf_ofFn_at {V : Type*} [DecidableEq V] {n : ℕ} {f : Fin n → V}
    (simple : (List.ofFn f).Nodup) (index : Fin n) {v : V} (on : f index = v) :
    (List.ofFn f).idxOf v = index.val := by
  have bound : index.val < (List.ofFn f).length := by simp
  have equal : (List.ofFn f).idxOf (f index) = index.val := by
    simpa only [List.getElem_ofFn] using simple.idxOf_getElem _ bound
  rwa [on] at equal

private theorem momentRow_increases {R : Type*} [CommRing R] [DecidableEq R] {layers k : ℕ}
    {layer : Fin layers → R} {line : MomentLine R k} {u v : MomentVertex R layers k}
    (step : Before (momentRow layer) line u v) : u.1 < v.1 := by
  have ordered := step.2.2
  change u.1.val < v.1.val
  unfold momentRow at ordered
  rwa [idxOf_ofFn_at (momentRow_simple layer line) u.1 (on_momentRow.mp step.1),
    idxOf_ofFn_at (momentRow_simple layer line) v.1 (on_momentRow.mp step.2.1)] at ordered

private theorem momentRow_at_slope {R : Type*} [CommRing R] {layers k : ℕ}
    {layer : Fin layers → R} {a b : MomentLine R k} {v : MomentVertex R layers k}
    (onA : v ∈ momentRow layer a) (onB : v ∈ momentRow layer b) (same : a.1 = b.1) : a = b := by
  have joined := (on_momentRow.mp onA).trans (on_momentRow.mp onB).symm
  have coords := congrArg Prod.snd joined
  refine Prod.ext same (funext fun slot => ?_)
  have atSlot := congrFun coords slot
  dsimp only [momentPoint] at atSlot
  rw [same] at atSlot
  exact add_right_cancel atSlot

private theorem momentRow_difference {R : Type*} [CommRing R] {layers k : ℕ}
    {layer : Fin layers → R} {line : MomentLine R k} {u v : MomentVertex R layers k}
    (onU : u ∈ momentRow layer line) (onV : v ∈ momentRow layer line) (j : Fin (k-1)) :
    v.2 j-u.2 j = (layer v.1-layer u.1)*line.1^(j.val+1) := by
  have atU := congrFun (congrArg Prod.snd (on_momentRow.mp onU)) j
  have atV := congrFun (congrArg Prod.snd (on_momentRow.mp onV)) j
  dsimp only [momentPoint] at atU atV
  linear_combination atU-atV

private theorem fin_sum_consecutive_sub {E : Type*} [AddCommGroup E] {d : ℕ}
    (f : Fin (d+2) → E) :
    (∑ i : Fin (d+1), (f i.succ-f i.castSucc)) = f (Fin.last (d+1))-f 0 := by
  rw [sum_sub_distrib]
  have first := Fin.sum_univ_succ f
  have last := Fin.sum_univ_castSucc f
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    calc
      _ = f 0 + ∑ i : Fin (d+1), f i.succ := add_comm _ _
      _ = ∑ j, f j := first.symm
      _ = (∑ i : Fin (d+1), f i.castSucc) + f (Fin.last (d+1)) := last
      _ = _ := add_comm _ _)

private theorem momentVandermonde_coefficients {R : Type*} [CommRing R] [DecidableEq R] {k d : ℕ}
    (labels shifts : Fin (d+2) → R) (fits : (univ.image labels).card ≤ k)
    (differences : ∀ a ∈ univ.image labels, ∀ b ∈ univ.image labels, a ≠ b → IsUnit (b-a))
    (moment : ∀ j < k, (∑ i, shifts i*(labels i)^j) = 0) (value : R)
    (present : value ∈ Finset.univ.image labels) :
    (∑ i, if labels i = value then shifts i else 0) = 0 := by
  classical
  let support := univ.image labels
  let coefficient (v : R) := ∑ i, if labels i = v then shifts i else 0
  have rearranged (j : ℕ) (jFit : j < k) : (∑ v ∈ support, coefficient v*v^j) = 0 := calc
    _ = ∑ i, ∑ v ∈ support, (if labels i = v then shifts i else 0)*v^j := by
      simp only [coefficient,sum_mul]
      rw [sum_comm]
    _ = ∑ i, shifts i*(labels i)^j := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single_of_mem (labels i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)]
      · simp
      · intro v _ unequal
        simp [unequal.symm]
    _ = 0 := moment j jFit
  let S := {v : R // v ∈ support}
  let enumeration := (Fintype.equivFin S).symm
  let slopes (i : Fin (Fintype.card S)) := (enumeration i).val
  have injective : Function.Injective slopes := Subtype.val_injective.comp enumeration.injective
  have few : Fintype.card S ≤ k := by
    rw [Fintype.card_coe]
    exact fits
  have all (j : Fin (Fintype.card S)) : (∑ i, coefficient (slopes i)*(slopes i)^(j:ℕ)) = 0 := calc
    _ = ∑ v : S, coefficient v.val*v.val^(j:ℕ) :=
      Equiv.sum_comp enumeration (fun v => coefficient v.val*v.val^(j:ℕ))
    _ = ∑ v ∈ support, coefficient v*v^(j:ℕ) := Finset.sum_coe_sort support (fun v => coefficient v*v^(j:ℕ))
    _ = 0 := rearranged _ (j.isLt.trans_le few)
  have detUnit : IsUnit (Matrix.vandermonde slopes).det := by
    rw [Matrix.det_vandermonde]
    apply IsUnit.prod_univ_iff.mpr
    intro i
    apply IsUnit.prod_iff.mpr
    intro j greater
    exact differences (slopes i) (enumeration i).property (slopes j) (enumeration j).property
      (injective.ne (mem_Ioi.mp greater).ne)
  have zero := Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_vecMul_eq_zero
    detUnit.mem_nonZeroDivisors (funext all)
  have selected := congrFun zero ((Fintype.equivFin S) ⟨value,present⟩)
  change coefficient (slopes ((Fintype.equivFin S) ⟨value,present⟩)) = 0 at selected
  simpa only [slopes,enumeration,Equiv.symm_apply_apply,coefficient] using selected

/-- The sum of the selected forward increments is nonzero whenever
the first increment is selected. This is the only additive property
needed of the layer coordinates in the moment construction. -/
def MomentLayerSeparating {R : Type*} [AddCommGroup R] {layers : ℕ} (layer : Fin layers → R) : Prop :=
  ∀ (d : ℕ) (x : Fin (d+2) → Fin layers), StrictMono x →
    ∀ selected : Finset (Fin (d+1)), 0 ∈ selected →
      (∑ i ∈ selected, (layer (x i.succ)-layer (x i.castSucc))) ≠ 0

/-- Through a fixed bridge cutoff, selected increments of the first
arc's slope can be separated only on nonconsecutive arc slots. -/
def MomentLayerSeparatingThrough {R : Type*} [AddCommGroup R] {layers : ℕ}
    (layer : Fin layers → R) (cutoff : ℕ) : Prop :=
  ∀ (d : ℕ), d+2≤cutoff → ∀ (x : Fin (d+2) → Fin layers), StrictMono x →
    ∀ selected : Finset (Fin (d+1)), 0 ∈ selected →
      (∀ i : Fin d, i.castSucc ∈ selected → i.succ ∉ selected) →
      (∑ i ∈ selected, (layer (x i.succ)-layer (x i.castSucc))) ≠ 0

private theorem MomentLayerSeparating.through {R : Type*} [AddCommGroup R] {layers : ℕ}
    {layer : Fin layers → R} (separates : MomentLayerSeparating layer) (cutoff : ℕ) :
    MomentLayerSeparatingThrough layer cutoff :=
  fun d _ x ordered selected first _ => separates d x ordered selected first

private def momentBridgeLabels {R : Type*} [CommRing R] [DecidableEq R] {layers k d : ℕ}
    {layer : Fin layers → R}
    (bridge : Bridge (Before (momentRow (k := k) layer)) d) : Fin (d+2) → R :=
  Fin.cases bridge.river.1 (fun i => (bridge.arc i).1)

private theorem momentBridge_impossible_of_few_slopes {R : Type*} [CommRing R] [DecidableEq R]
    {layers k d cutoff : ℕ} {layer : Fin layers → R}
    (separates : MomentLayerSeparatingThrough layer cutoff) (size : d+2≤cutoff)
    (bridge : Bridge (Before (momentRow (k := k) layer)) d)
    (fits : (univ.image (momentBridgeLabels bridge)).card ≤ k)
    (differences : ∀ a ∈ univ.image (momentBridgeLabels bridge),
      ∀ b ∈ univ.image (momentBridgeLabels bridge), a ≠ b → IsUnit (b-a)) : False := by
  classical
  let x (j : Fin (d+2)) := (bridge.vertex j).1
  let xField (j : Fin (d+2)) := layer (x j)
  let labels := momentBridgeLabels bridge
  let shifts : Fin (d+2) → R :=
    Fin.cases (xField 0-xField (Fin.last (d+1))) (fun i => xField i.succ-xField i.castSucc)
  have increasing : StrictMono x :=
    Fin.strictMono_iff_lt_succ.mpr fun i => momentRow_increases (bridge.arcStep i)
  have moments (j : ℕ) (jFit : j < k) : (∑ i, shifts i*(labels i)^j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [labels,momentBridgeLabels,shifts,Fin.cases_zero,Fin.cases_succ]
    by_cases zero : j = 0
    · subst j
      simp only [pow_zero,mul_one]
      rw [fin_sum_consecutive_sub xField]
      ring
    · let slot : Fin (k-1) := ⟨j-1,by omega⟩
      let coord (i : Fin (d+2)) := (bridge.vertex i).2 slot
      have exponent : slot.val+1 = j := by dsimp only [slot]; omega
      have river : coord (Fin.last (d+1))-coord 0 =
          (xField (Fin.last (d+1))-xField 0)*bridge.river.1^j := by
        have step := momentRow_difference bridge.riverStep.1 bridge.riverStep.2.1 slot
        rw [exponent] at step
        exact step
      have arc (i : Fin (d+1)) : coord i.succ-coord i.castSucc =
          (xField i.succ-xField i.castSucc)*(bridge.arc i).1^j := by
        have step := momentRow_difference (bridge.arcStep i).1 (bridge.arcStep i).2.1 slot
        rw [exponent] at step
        exact step
      have backward : (xField 0-xField (Fin.last (d+1)))*bridge.river.1^j =
          coord 0-coord (Fin.last (d+1)) := by linear_combination river
      rw [backward]
      simp_rw [← arc]
      rw [fin_sum_consecutive_sub coord]
      ring
  let slope := (bridge.arc 0).1
  have riverSlope : bridge.river.1 ≠ slope := fun same =>
    bridge.river_ne_arc 0 (momentRow_at_slope bridge.riverStep.1 (bridge.arcStep 0).1 same)
  have occurs : slope ∈ univ.image labels := by
    refine mem_image.mpr ⟨(0:Fin (d+1)).succ,mem_univ _,?_⟩
    exact Fin.cases_succ _
  have forced := momentVandermonde_coefficients labels shifts fits differences moments slope occurs
  have riverOut : ¬ labels 0 = slope := by
    change Fin.cases bridge.river.1 (fun i => (bridge.arc i).1) 0 ≠ slope
    rwa [Fin.cases_zero]
  rw [Fin.sum_univ_succ,ite_eq_right riverOut,zero_add] at forced
  have labelOfArc (i : Fin (d+1)) : labels i.succ = (bridge.arc i).1 := Fin.cases_succ _
  have shiftOfArc (i : Fin (d+1)) : shifts i.succ = xField i.succ-xField i.castSucc := Fin.cases_succ _
  simp only [labelOfArc, shiftOfArc] at forced
  let selected := univ.filter fun i : Fin (d+1) => (bridge.arc i).1 = slope
  have first : 0 ∈ selected := by simp [selected,slope]
  have sumZero : (∑ i ∈ selected, (layer (x i.succ)-layer (x i.castSucc))) = 0 := by
    rw [show selected = univ.filter (fun i => (bridge.arc i).1 = slope) from rfl, sum_filter]
    exact forced
  have nonconsecutive (i : Fin d) (on : i.castSucc ∈ selected) : i.succ ∉ selected := by
    intro next
    have firstSlope := (mem_filter.mp on).2
    have nextSlope := (mem_filter.mp next).2
    have crossed : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    have src := (bridge.arcStep i.castSucc).2.1
    rw [crossed] at src
    have same := momentRow_at_slope src (bridge.arcStep i.succ).1 (firstSlope.trans nextSlope.symm)
    exact (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne (bridge.distinctArcs same)
  exact separates d size x increasing selected first nonconsecutive sumZero

private def momentLineThrough {R : Type*} [CommRing R] {layers k : ℕ}
    (layer : Fin layers → R) (v : MomentVertex R layers k) (slope : R) : MomentLine R k :=
  (slope,fun j => v.2 j-slope^(j.val+1)*layer v.1)

private theorem momentLineThrough_on {R : Type*} [CommRing R] {layers k : ℕ}
    (layer : Fin layers → R) (v : MomentVertex R layers k) (slope : R) :
    v ∈ momentRow layer (momentLineThrough layer v slope) := by
  apply on_momentRow.mpr
  exact Prod.ext rfl (funext fun j => sub_add_cancel _ _)

private theorem moment_rows_full_of_layer_test {R : Type*} [CommRing R] [DecidableEq R]
    {layers slopes k cutoff : ℕ} {layer : Fin layers → R}
    (separates : MomentLayerSeparatingThrough layer cutoff)
    (slope : Fin slopes → R) (slopeInjective : Function.Injective slope)
    (slopeDifference : ∀ i j, i ≠ j → IsUnit (slope j-slope i))
    (enough : min (min cutoff layers) slopes ≤ k) :
    BridgeFree (Before (fun i : Fin slopes × (Fin (k-1) → R) =>
      momentRow layer (slope i.1,i.2))) cutoff := by
  classical
  intro d size
  refine ⟨fun bridge => ?_⟩
  let liftRow (i : Fin slopes × (Fin (k-1) → R)) : MomentLine R k := (slope i.1,i.2)
  have rowInjective : Function.Injective liftRow := fun _ _ same =>
    Prod.ext (slopeInjective (congrArg (fun line : MomentLine R k => line.1) same))
      (congrArg (fun line : MomentLine R k => line.2) same)
  have increasing : StrictMono (fun i => (bridge.vertex i).1) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => momentRow_increases (bridge.arcStep i)
  have layerBound : d+2 ≤ layers := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ increasing.injective
  let old : Bridge (Before (momentRow layer)) d :=
    bridge.mapPaths liftRow rowInjective (fun _ _ _ along => along)
  have imageFit : univ.image (momentBridgeLabels old) ⊆ univ.image slope := by
    intro a found
    obtain ⟨j,_,rfl⟩ := mem_image.mp found
    refine Fin.cases (motive := fun j => momentBridgeLabels old j ∈ univ.image slope) ?_ ?_ j
    · exact mem_image.mpr ⟨bridge.river.1,mem_univ _,rfl⟩
    · intro i
      exact mem_image.mpr ⟨(bridge.arc i).1,mem_univ _,rfl⟩
  have slopeCount : (univ.image (momentBridgeLabels old)).card ≤ slopes :=
    (card_le_card imageFit).trans (card_image_le.trans (by simp))
  have vertexCount : (univ.image (momentBridgeLabels old)).card ≤ d+2 := card_image_le.trans (by simp)
  refine momentBridge_impossible_of_few_slopes separates size old
    ((le_min (vertexCount.trans (le_min size layerBound)) slopeCount).trans enough) ?_
  intro a left b right different
  obtain ⟨i,_,rfl⟩ := mem_image.mp (imageFit left)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (imageFit right)
  exact slopeDifference i j (fun same => different (congrArg slope same))

private theorem moment_rectangular_rows_of_slope_test {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (q k : ℕ) (card : Fintype.card R = q) (two : 2 ≤ k)
    {layers slopes : ℕ} (long : 2 ≤ layers) (layer : Fin layers → R) (slope : Fin slopes → R)
    (slopeInjective : Function.Injective slope)
    (separated : ∃ first next : Fin layers, ∀ i j, (layer next-layer first)*(slope j-slope i) = 0 → i = j)
    (admissible : ℕ → Prop)
    (safe : ∀ cutoff, admissible cutoff → BridgeFree (Before
      (fun i : Fin slopes × (Fin (k-1) → R) => momentRow layer (slope i.1,i.2))) cutoff) :
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ cutoff, admissible cutoff → BridgeFree (Before rows) cutoff) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  let C := Fin (k-1) → R
  let X := Fin layers × C
  let I := Fin slopes × C
  let n := layers*q^(k-1)
  let p := slopes*q^(k-1)
  let liftRow (i : I) : MomentLine R k := (slope i.1,i.2)
  have rowInjective : Function.Injective liftRow := fun _ _ same =>
    Prod.ext (slopeInjective (congrArg (fun line : MomentLine R k => line.1) same))
      (congrArg (fun line : MomentLine R k => line.2) same)
  let raw (i : I) := momentRow layer (liftRow i)
  have rawSimple (i : I) : (raw i).Nodup := momentRow_simple layer (liftRow i)
  have rawDistinct : Function.Injective raw := by
    intro a b equal
    obtain ⟨first,next,separation⟩ := separated
    let u := momentPoint layer (liftRow a) first
    let v := momentPoint layer (liftRow a) next
    let slot : Fin (k-1) := ⟨0,by omega⟩
    have uOn : u ∈ raw a := List.mem_ofFn.mpr ⟨first,rfl⟩
    have vOn : v ∈ raw a := List.mem_ofFn.mpr ⟨next,rfl⟩
    have slopeOf {i : I} (onU : u ∈ raw i) (onV : v ∈ raw i) :
        v.2 slot-u.2 slot = (layer next-layer first)*slope i.1 := by
      have difference := momentRow_difference onU onV slot
      change v.2 slot-u.2 slot = (layer next-layer first)*(slope i.1)^1 at difference
      simpa only [pow_one] using difference
    have otherU : u ∈ raw b := equal ▸ uOn
    have otherV : v ∈ raw b := equal ▸ vOn
    have same := (slopeOf uOn vOn).symm.trans (slopeOf otherU otherV)
    have labels : a.1 = b.1 := separation _ _ (by rw [mul_sub,same,sub_self])
    exact rowInjective (momentRow_at_slope uOn otherU (congrArg slope labels))
  have rawDegrees (v : X) : (occurrences (fun i => (raw i).toFinset) v).card = slopes := by
    let through (j : Fin slopes) : I := (j,(momentLineThrough layer v (slope j)).2)
    have throughRow (j : Fin slopes) :
        liftRow (through j) = momentLineThrough layer v (slope j) := rfl
    have unique : Function.Injective through := fun _ _ same => congrArg Prod.fst same
    have all : occurrences (fun i => (raw i).toFinset) v = univ.image through := by
      ext i
      rw [mem_occurrences,List.mem_toFinset,mem_image]
      constructor
      · intro on
        refine ⟨i.1,mem_univ _,rowInjective ?_⟩
        rw [throughRow]
        exact momentRow_at_slope (momentLineThrough_on _ _ _) on rfl
      · rintro ⟨j,_,rfl⟩
        change v ∈ momentRow layer (liftRow (through j))
        rw [throughRow]
        exact momentLineThrough_on _ _ _
    rw [all,card_image_of_injective _ unique,card_univ,Fintype.card_fin]
  have counts : Fintype.card C = q^(k-1) := by simp [C,card]
  have vertexCard : Fintype.card X = n := by simp [X,n,counts]
  have lineCard : Fintype.card I = p := by simp [I,p,counts]
  let vertex := Fintype.equivFinOfCardEq vertexCard
  let line := Fintype.equivFinOfCardEq lineCard
  let rows (i : Fin p) := (raw (line.symm i)).map vertex
  have decode (i : Fin p) : (rows i).map vertex.symm = raw (line.symm i) := by simp [rows,List.map_map]
  have simple (i : Fin p) : (rows i).Nodup := (rawSimple _).map vertex.injective
  have lengths (i : Fin p) : (rows i).length = layers := by simp [rows,raw,momentRow]
  have injective : Function.Injective rows :=
    (List.map_injective_iff.mpr vertex.injective).comp (rawDistinct.comp line.symm.injective)
  have free (cutoff : ℕ) (enough : admissible cutoff) : BridgeFree (Before rows) cutoff := by
    intro d size
    refine ⟨fun bridge => ?_⟩
    let moved : Bridge (Before (raw ∘ line.symm)) d :=
      bridge.mapVertices vertex.symm vertex.symm.injective (fun i _ _ along => by
        simpa only [SourceAudit.BeforeIn,decode,Function.comp_apply] using listBefore_map vertex.symm
          ((decode i).symm ▸ rawSimple (line.symm i)) along)
    exact (safe cutoff enough size).false
      (moved.mapPaths line.symm line.symm.injective (fun _ _ _ along => along))
  have degrees (v : Fin n) : (occurrences (fun i => (rows i).toFinset) v).card = slopes := by
    have mapped : occurrences (fun i => (rows i).toFinset) v =
        (occurrences (fun j => (raw j).toFinset) (vertex.symm v)).map line.toEmbedding := by
      ext i
      simp only [mem_map_equiv,mem_occurrences,List.mem_toFinset]
      change v ∈ (raw (line.symm i)).map vertex ↔ vertex.symm v ∈ raw (line.symm i)
      constructor
      · intro present
        obtain ⟨x,on,same⟩ := List.mem_map.mp present
        have back : x = vertex.symm v := by rw [← same,Equiv.symm_apply_apply]
        exact back ▸ on
      · intro present
        exact List.mem_map.mpr ⟨vertex.symm v,present,vertex.apply_symm_apply v⟩
    rw [mapped,card_map,rawDegrees]
  have caps : listOutputAverageCaps rows := by
    apply listOutputAverageCaps_of_widths rows simple slopes layers
    · intro v
      rw [degrees]
      exact ⟨div_le_self (by positivity) (by norm_num),le_rfl⟩
    · intro i
      rw [lengths]
      exact ⟨div_le_self (by positivity) (by norm_num),le_rfl⟩
  exact ⟨rows,injective,fun i => ⟨List.length_pos_iff.mp (by rw [lengths]; omega),simple i,lengths i⟩,
    free,by simp [lengths,Nat.mul_comm],degrees,caps⟩

private theorem moment_rectangular_rows_of_layer_test {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (q k : ℕ) (card : Fintype.card R = q) (two : 2 ≤ k)
    {layers slopes : ℕ} (long : 2 ≤ layers) (layer : Fin layers → R)
    (initial : MomentLayerSeparatingThrough layer 2) (slope : Fin slopes → R)
    (slopeInjective : Function.Injective slope)
    (slopeDifference : ∀ i j, i ≠ j → IsUnit (slope j-slope i))
    (admissible : ℕ → Prop)
    (safe : ∀ cutoff, admissible cutoff → BridgeFree (Before
      (fun i : Fin slopes × (Fin (k-1) → R) => momentRow layer (slope i.1,i.2))) cutoff) :
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ cutoff, admissible cutoff → BridgeFree (Before rows) cutoff) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  apply moment_rectangular_rows_of_slope_test q k card two long layer slope slopeInjective _ admissible safe
  let first : Fin layers := ⟨0,by omega⟩
  let next : Fin layers := ⟨1,by omega⟩
  let pair : Fin 2 → Fin layers := Fin.cases first (fun _ => next)
  have increasing : StrictMono pair := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    change 0 < 1
    omega
  have diffNonzero : layer next-layer first ≠ 0 := by
    simpa only [sum_singleton,pair,Fin.castSucc_zero,Fin.cases_zero,Fin.cases_succ] using
      initial 0 le_rfl pair increasing {0} (mem_singleton_self 0) (fun i => i.elim0)
  refine ⟨first,next,fun i j zero => ?_⟩
  by_contra different
  exact diffNonzero ((slopeDifference _ _ different).mul_left_inj.mp (by simpa only [zero_mul] using zero))

/-- Rectangular moment rows over a finite ring. A separating layer
encoding and unit slope differences suffice for full bridge exclusion. -/
theorem moment_rectangular_full_rows {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (q k : ℕ) (card : Fintype.card R = q) (two : 2 ≤ k)
    {layers slopes : ℕ} (long : 2 ≤ layers) (layer : Fin layers → R)
    (separates : MomentLayerSeparating layer) (slope : Fin slopes → R)
    (slopeInjective : Function.Injective slope)
    (slopeDifference : ∀ i j, i ≠ j → IsUnit (slope j-slope i)) :
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ cutoff, min (min cutoff layers) slopes ≤ k → BridgeFree (Before rows) cutoff) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  exact moment_rectangular_rows_of_layer_test q k card two long layer (separates.through 2)
    slope slopeInjective slopeDifference (fun cutoff => min (min cutoff layers) slopes ≤ k)
    (fun cutoff enough => moment_rows_full_of_layer_test (separates.through cutoff)
      slope slopeInjective slopeDifference enough)

/-- A layer test through a single cutoff suffices for a rectangular
block at that cutoff. The test only checks nonconsecutive selections. -/
theorem moment_rectangular_full_rows_with_layer_test {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (q k : ℕ) (card : Fintype.card R = q) (two : 2 ≤ k)
    {layers slopes : ℕ} (long : 2 ≤ layers) (layer : Fin layers → R)
    {cutoff : ℕ} (twoCutoff : 2 ≤ cutoff) (checked : MomentLayerSeparatingThrough layer cutoff)
    (slope : Fin slopes → R) (slopeInjective : Function.Injective slope)
    (slopeDifference : ∀ i j, i ≠ j → IsUnit (slope j-slope i))
    (enough : min (min cutoff layers) slopes ≤ k) :
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      BridgeFree (Before rows) cutoff ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  have initial : MomentLayerSeparatingThrough layer 2 :=
    fun d size => checked d (size.trans twoCutoff)
  obtain ⟨rows,distinct,valid,free,mass,degrees,caps⟩ :=
    moment_rectangular_rows_of_layer_test q k card two long layer initial slope slopeInjective slopeDifference
      (fun c => c = cutoff) (fun c equal => equal.symm ▸
        moment_rows_full_of_layer_test checked slope slopeInjective slopeDifference enough)
  exact ⟨rows,distinct,valid,free cutoff rfl,mass,degrees,caps⟩

private theorem residue_increment_sum_ne_zero {q d : ℕ}
    (x : Fin (d+2) → ℕ) (ordered : Monotone x)
    (rises : x ((0 : Fin (d+1)).castSucc) < x ((0 : Fin (d+1)).succ))
    (bounded : x (Fin.last (d+1)) < q) (selected : Finset (Fin (d+1))) (first : 0 ∈ selected) :
    (∑ i ∈ selected, ((x i.succ:ZMod q)-(x i.castSucc:ZMod q))) ≠ 0 := by
  let increment (i : Fin (d+1)) := x i.succ-x i.castSucc
  have step (i : Fin (d+1)) : x i.castSucc ≤ x i.succ := ordered Fin.castSucc_lt_succ.le
  have ends : x 0 ≤ x (Fin.last (d+1)) := ordered (Fin.zero_le _)
  have total : (∑ i, increment i) = x (Fin.last (d+1))-x 0 := by
    apply Int.ofNat_inj.mp
    calc
      _ = ∑ i : Fin (d+1), ((x i.succ:ℤ)-(x i.castSucc:ℤ)) := by
        rw [Nat.cast_sum]
        exact sum_congr rfl (fun i _ => Nat.cast_sub (step i))
      _ = (x (Fin.last (d+1)):ℤ)-(x 0:ℤ) :=
        fin_sum_consecutive_sub (fun j => (x j:ℤ))
      _ = _ := (Nat.cast_sub ends).symm
  let count := ∑ i ∈ selected, increment i
  have positive : 0 < count :=
    (Nat.sub_pos_of_lt rises).trans_le (single_le_sum (f := increment) (fun _ _ => Nat.zero_le _) first)
  have smaller : count < q := calc
    _ ≤ ∑ i, increment i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = x (Fin.last (d+1))-x 0 := total
    _ ≤ x (Fin.last (d+1)) := Nat.sub_le _ _
    _ < q := bounded
  intro zero
  have castZero : (count:ZMod q) = 0 := by
    dsimp only [count]
    rw [Nat.cast_sum]
    refine (sum_congr rfl (fun i _ => Nat.cast_sub (step i))).trans zero
  exact (not_le_of_gt smaller) (Nat.le_of_dvd positive ((ZMod.natCast_eq_zero_iff count q).mp castZero))

private theorem residue_layers_separate {q layers : ℕ} (layersFit : layers ≤ q) :
    MomentLayerSeparating (fun x : Fin layers => (x.val : ZMod q)) := by
  intro d x ordered selected first
  exact residue_increment_sum_ne_zero (fun i => (x i).val)
    (fun _ _ h => ordered.monotone h) (ordered Fin.castSucc_lt_succ)
    ((x (Fin.last (d+1))).isLt.trans_le layersFit) selected first

/-- The moment construction works over a residue ring when every
positive difference of selected slopes is coprime to the modulus. -/
theorem moment_rectangular_full_rows_of_coprime_differences (q k : ℕ) (two : 2 ≤ k)
    {layers slopes : ℕ} (long : 2 ≤ layers) (layersFit : layers ≤ q) (slopesFit : slopes ≤ q)
    (coprime : ∀ gap : ℕ, 0 < gap → gap < slopes → Nat.Coprime gap q) :
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ cutoff, min (min cutoff layers) slopes ≤ k → BridgeFree (Before rows) cutoff) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  let : NeZero q := ⟨by omega⟩
  let slope (s : Fin slopes) : ZMod q := s.val
  have slopeInjective : Function.Injective slope := by
    intro i j same
    have values := congrArg ZMod.val same
    simp only [slope,ZMod.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le slopesFit),
      Nat.mod_eq_of_lt (j.isLt.trans_le slopesFit)] at values
    exact Fin.ext values
  have increasingUnit {i j : Fin slopes} (earlier : i < j) : IsUnit (slope j - slope i) := by
    let gap := j.val-i.val
    have gapPos : 0 < gap := Nat.sub_pos_of_lt earlier
    have gapFit : gap < slopes := (Nat.sub_le _ _).trans_lt j.isLt
    rw [show slope j - slope i = (gap : ZMod q) from (Nat.cast_sub earlier.le).symm]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (coprime gap gapPos gapFit)
  refine moment_rectangular_full_rows q k (ZMod.card q) two long
    (fun x => (x.val:ZMod q)) (residue_layers_separate layersFit) slope slopeInjective ?_
  intro i j different
  rcases lt_or_gt_of_ne different with ij | ji
  · exact increasingUnit ij
  · simpa only [neg_sub] using (increasingUnit ji).neg

/-- Prime moduli make all differences of the selected slopes units.
The bridge bound may count the layers, slopes, or cutoff. -/
theorem prime_moment_rectangular_full_rows_with_slope_bound (q k : ℕ) [Fact (Nat.Prime q)] (two : 2 ≤ k)
    {layers slopes : ℕ} (long : 2 ≤ layers) (layersFit : layers ≤ q) (slopesFit : slopes ≤ q) :
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ cutoff, min (min cutoff layers) slopes ≤ k → BridgeFree (Before rows) cutoff) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  apply moment_rectangular_full_rows_of_coprime_differences q k two long layersFit slopesFit
  intro gap positive small
  have prime : Nat.Prime q := Fact.out
  exact (Nat.coprime_of_lt_prime positive.ne' (small.trans_le slopesFit) prime).symm

/-- Rectangular prime moment rows exclude bridges through the moment
rank, and every vertex has one row per included slope. -/
theorem prime_moment_rectangular_full_rows (q k : ℕ) [Fact (Nat.Prime q)] (two : 2 ≤ k)
    {layers slopes : ℕ} (long : 2 ≤ layers) (layersFit : layers ≤ q) (slopesFit : slopes ≤ q) :
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ cutoff, min cutoff layers ≤ k → BridgeFree (Before rows) cutoff) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  obtain ⟨rows,injective,valid,free,mass,degrees,caps⟩ :=
    prime_moment_rectangular_full_rows_with_slope_bound q k two long layersFit slopesFit
  exact ⟨rows,injective,valid,fun cutoff enough => free cutoff ((min_le_left _ _).trans enough),mass,degrees,caps⟩

/-- Over the field of prime order `q`, use the first `k-1` moments of
the slope and order every row by the natural first coordinate. For
any `k ≥ 2` this gives `q^k` distinct nonempty simple rows on `q^k`
vertices, all degrees and lengths `q`, mass `q^(k+1)`, and full
exclusion through size `k`. When `q ≤ k`, it excludes every full bridge. -/
theorem prime_moment_full_rows (q k : ℕ) [Fact (Nat.Prime q)] (two : 2 ≤ k) :
    ∃ rows : Fin (q^k) → List (Fin (q^k)), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = q) ∧
      (∀ cutoff, min cutoff q ≤ k → BridgeFree (Before rows) cutoff) ∧
      (∑ i, (rows i).length) = q^(k+1) ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = q) ∧ listOutputAverageCaps rows := by
  have prime : Nat.Prime q := Fact.out
  have volume : q*q^(k-1) = q^k := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [pow_succ' q k,← volume]
  exact prime_moment_rectangular_full_rows q k two prime.two_le (le_refl q) (le_refl q)

/-- Encode successive layers by filling basis coordinates up to the characteristic minus one. -/
theorem momentLayerSeparating_of_basis {b extension layers : ℕ} [Fact (Nat.Prime b)]
    {K : Type*} [AddCommGroup K] [Module (ZMod b) K]
    (basis : Module.Basis (Fin extension) (ZMod b) K)
    (room : layers ≤ extension*(b-1)+1) :
    MomentLayerSeparating (fun x : Fin layers =>
      basis.equivFun.symm (fun i => (min (b-1) (x.val-i.val*(b-1)):ℕ))) := by
  intro d x increasing selected first zero
  let span := b-1
  have prime : Nat.Prime b := Fact.out
  have positive : 0<span := Nat.sub_pos_of_lt prime.one_lt
  let start := (x (0 : Fin (d+1)).castSucc).val
  let next := (x (0 : Fin (d+1)).succ).val
  have ahead : start<next := increasing Fin.castSucc_lt_succ
  have fits : next<layers := (x (0 : Fin (d+1)).succ).isLt
  let cut : Fin extension := ⟨start/span, (Nat.div_lt_iff_lt_mul positive).mpr (by
    change layers ≤ extension*span+1 at room
    omega)⟩
  let base := cut.val*span
  have startsIn : base≤start := Nat.div_mul_le_self start span
  have startsBeforeEnd : start<base+span := by
    have endBound := Nat.lt_mul_div_succ start positive
    rw [Nat.mul_comm span, Nat.add_mul, one_mul] at endBound
    exact endBound
  let y (i : Fin (d+2)) := min span ((x i).val-base)
  have ordered : Monotone y := fun _ _ h =>
    min_le_min_left _ (Nat.sub_le_sub_right (increasing.monotone h) base)
  have firstRises : y (0 : Fin (d+1)).castSucc < y (0 : Fin (d+1)).succ := by
    change min span (start-base) < min span (next-base)
    omega
  have bounded : y (Fin.last (d+1)) < b := by
    exact (min_le_left _ _).trans_lt (Nat.sub_lt prime.pos (by decide))
  have atCut := congrArg (basis.coord cut) zero
  simp only [map_sum,map_sub,map_zero,Module.Basis.coord_equivFun_symm] at atCut
  exact residue_increment_sum_ne_zero y ordered firstRises bounded selected first atCut

/-- A finite field of order b^extension supplies that many slopes.
Each basis coordinate can accommodate b-1 forward layer increments
without wrapping, and the first increment chooses one such coordinate. -/
theorem moment_rectangular_full_rows_of_prime_power (b extension k : ℕ) [Fact (Nat.Prime b)]
    (positive : 0<extension) (two : 2≤k)
    {layers slopes : ℕ} (long : 2≤layers)
    (layerRoom : layers≤extension*(b-1)+1) (slopeRoom : slopes≤b^extension) :
    let q := b^extension
    let n := layers*q^(k-1)
    let p := slopes*q^(k-1)
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ cutoff, min (min cutoff layers) slopes ≤ k → BridgeFree (Before rows) cutoff) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  let K := GaloisField b extension
  let : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = b^extension :=
    (Nat.card_eq_fintype_card).symm.trans (GaloisField.card b extension positive.ne')
  let basis := Module.finBasisOfFinrankEq (ZMod b) K (GaloisField.finrank b positive.ne')
  let layer (x : Fin layers) : K :=
    basis.equivFun.symm (fun i => (min (b-1) (x.val-i.val*(b-1)):ℕ))
  let slope (i : Fin slopes) : K := (Fintype.equivFinOfCardEq card).symm (Fin.castLE slopeRoom i)
  have slopeInjective : Function.Injective slope :=
    (Fintype.equivFinOfCardEq card).symm.injective.comp (Fin.castLE_injective slopeRoom)
  exact moment_rectangular_full_rows _ k card two long layer (momentLayerSeparating_of_basis basis layerRoom)
    slope slopeInjective (fun i j different =>
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (slopeInjective.ne different.symm)))

private theorem moment_rows_have_bridge_of_zero_increment_sum {R : Type*} [CommRing R] [DecidableEq R]
    [Fintype R]
    {layers slopes k : ℕ} (two : 2 ≤ k) (layer : Fin layers → R) (slope : Fin slopes → R)
    {a b : Fin slopes} (different : a ≠ b) (unit : IsUnit (slope a-slope b))
    {d : ℕ} (x : Fin (d+2) → Fin layers) (increases : StrictMono x)
    (initial : Finset (Fin (d+1))) (present : initial.Nonempty)
    (vanishes : (∑ i ∈ initial, (layer (x i.succ)-layer (x i.castSucc))) = 0) :
    ∃ j ≤ d, Nonempty (Bridge (Before (fun i : Fin slopes × (Fin (k-1) → R) =>
      momentRow layer (slope i.1,i.2))) j) := by
  classical
  let delta (i : Fin (d+1)) := layer (x i.succ)-layer (x i.castSucc)
  let candidates := univ.filter (fun s : Finset (Fin (d+1)) => s.Nonempty ∧ (∑ i ∈ s, delta i)=0)
  have candidate {s : Finset (Fin (d+1))} :
      s ∈ candidates ↔ s.Nonempty ∧ (∑ i ∈ s, delta i)=0 := by simp [candidates]
  obtain ⟨selected,belongs,minimal⟩ := exists_min_image candidates Finset.card
    ⟨initial, candidate.mpr ⟨present,vanishes⟩⟩
  obtain ⟨nonempty,cancels⟩ := candidate.mp belongs
  let lo := selected.min' nonempty
  let hi := selected.max' nonempty
  have loOn : lo ∈ selected := min'_mem _ _
  have hiOn : hi ∈ selected := max'_mem _ _
  have low {i} (on : i ∈ selected) : lo ≤ i := min'_le _ _ on
  have high {i} (on : i ∈ selected) : i ≤ hi := le_max' _ _ on
  let tally (j : ℕ) := ∑ i ∈ selected.filter (fun i => i.val < j), delta i
  have tallyStart : tally lo.val = 0 := by
    apply sum_eq_zero
    intro i on
    exact (Nat.not_lt_of_ge (low (mem_filter.mp on).1) (mem_filter.mp on).2).elim
  have tallyEnd : tally (hi.val+1) = 0 := by
    dsimp only [tally]
    rw [filter_eq_self.mpr (fun j on => Nat.lt_succ_of_le (high on))]
    exact cancels
  have tallyLive {i : Fin (d+1)} (past : lo < i) (room : i ≤ hi) : tally i.val ≠ 0 := by
    intro zero
    let s := selected.filter (fun j => j.val < i.val)
    have present : s.Nonempty := ⟨lo,mem_filter.mpr ⟨loOn,past⟩⟩
    have outside : hi ∉ s := fun on => (Nat.not_lt_of_ge room) (mem_filter.mp on).2
    have proper : s ⊂ selected := Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _,fun equal => outside (equal.symm ▸ hiOn)⟩
    exact (not_lt_of_ge (minimal s (candidate.mpr ⟨present,zero⟩))) (card_lt_card proper)
  have tallyStep (i : Fin (d+1)) : tally (i.val+1) = tally i.val + (if i ∈ selected then delta i else 0) := by
    have other {j : Fin (d+1)} (different : j ≠ i) : j.val < i.val+1 ↔ j.val < i.val := by
      have diff : j.val ≠ i.val := fun equal => different (Fin.ext equal)
      omega
    by_cases chosen : i ∈ selected
    · have next : selected.filter (fun j => j.val < i.val+1) =
          insert i (selected.filter (fun j => j.val < i.val)) := by
        ext j
        by_cases same : j=i
        · subst j
          simp [chosen]
        · simp only [mem_filter,mem_insert,same,false_or,other same]
      have omitted : i ∉ selected.filter (fun j => j.val < i.val) := by simp
      rw [ite_eq_left chosen]
      dsimp only [tally]
      rw [next,sum_insert omitted]
      exact add_comm _ _
    · have next : selected.filter (fun j => j.val < i.val+1) = selected.filter (fun j => j.val < i.val) := by
        ext j
        by_cases same : j=i
        · subst j
          simp [chosen]
        · simp only [mem_filter,other same]
      simp only [tally,next,ite_eq_right chosen,add_zero]
  let I := Fin slopes × (Fin (k-1) → R)
  let raw (i : I) := momentRow layer (slope i.1,i.2)
  let river : I := (b,0)
  let color (i : Fin (d+1)) := if i ∈ selected then a else b
  let point (j : Fin (d+2)) : MomentVertex R layers k :=
    (x j,fun s => (slope b)^(s.val+1)*layer (x j) +
      tally j.val*((slope a)^(s.val+1)-(slope b)^(s.val+1)))
  let arc (i : Fin (d+1)) : I :=
    (color i,(momentLineThrough layer (point i.castSucc) (slope (color i))).2)
  have riverOn {j} (zero : tally j.val=0) : point j ∈ raw river := by
    apply on_momentRow.mpr
    refine Prod.ext ?_ ?_
    · rfl
    funext s
    simp [momentPoint,point,river,zero]
  have arcStart (i : Fin (d+1)) : point i.castSucc ∈ raw (arc i) :=
    momentLineThrough_on _ _ _
  have pointDifference (i : Fin (d+1)) (s : Fin (k-1)) :
      (point i.succ).2 s-(point i.castSucc).2 s =
        (slope (color i))^(s.val+1)*delta i := by
    change (slope b)^(s.val+1)*layer (x i.succ) + tally (i.val+1)*
      ((slope a)^(s.val+1)-(slope b)^(s.val+1)) -
      ((slope b)^(s.val+1)*layer (x i.castSucc) + tally i.val*
        ((slope a)^(s.val+1)-(slope b)^(s.val+1))) = _
    rw [tallyStep]
    by_cases chosen : i ∈ selected <;> simp [color,chosen,delta] <;> ring
  have arcFinish (i : Fin (d+1)) : point i.succ ∈ raw (arc i) := by
    apply on_momentRow.mpr
    refine Prod.ext ?_ ?_
    · rfl
    funext s
    have travel := pointDifference i s
    change (point i.castSucc).2 s-(slope (color i))^(s.val+1)*layer (x i.castSucc) +
      (slope (color i))^(s.val+1)*layer (x i.succ) = (point i.succ).2 s
    dsimp only [delta] at travel
    linear_combination -travel
  have arcFresh (i : Fin (d+1)) (lower : lo ≤ i) (upper : i ≤ hi) : river ≠ arc i := by
    intro reused
    by_cases chosen : i ∈ selected
    · exact different (by simpa [river,arc,color,chosen] using (congrArg Prod.fst reused).symm)
    · have past : lo < i := lower.lt_of_ne (fun same => chosen (same ▸ loOn))
      let slot : Fin (k-1) := ⟨0,by omega⟩
      have intercept := congrArg (fun j : I => j.2 slot) reused
      change 0 = (slope b)^1*layer (x i.castSucc) + tally i.val*((slope a)^1-(slope b)^1) -
        (slope (color i))^1*layer (x i.castSucc) at intercept
      simp only [color,ite_eq_right chosen,pow_one] at intercept
      have zero : tally i.val*(slope a-slope b)=0 := by linear_combination -intercept
      exact tallyLive past upper (unit.mul_left_injective (zero.trans (zero_mul _).symm))
  let C := Fin (k-1) → R
  let vertexOrder : MomentVertex R layers k ≃ Lex (Fin layers × Fin (Fintype.card C)) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin C)).trans toLex
  let indexOrder := Fintype.equivFin I
  let paths (i : Fin (Fintype.card I)) :=
    (raw (indexOrder.symm i)).toFinset.map vertexOrder.toEmbedding
  have member {i v} : vertexOrder v ∈ paths (indexOrder i) ↔ v ∈ raw i := by
    simp [paths]
  have orderedStep {u v : MomentVertex R layers k} (earlier : u.1 < v.1) :
      vertexOrder u < vertexOrder v := Prod.Lex.toLex_lt_toLex.mpr (Or.inl earlier)
  let len := hi.val-lo.val
  have orderedBounds : lo.val ≤ hi.val := high loOn
  let lift (j : Fin (len+2)) : Fin (d+2) :=
    ⟨lo.val+j.val,by have jFit := j.isLt; have hiFit := hi.isLt; omega⟩
  let liftArc (j : Fin (len+1)) : Fin (d+1) :=
    ⟨lo.val+j.val,by have jFit := j.isLt; have hiFit := hi.isLt; omega⟩
  have liftLow : lift 0 = lo.castSucc := Fin.ext (by simp [lift])
  have liftHigh : lift (Fin.last (len+1)) = hi.succ := by
    apply Fin.ext
    change lo.val+(len+1) = hi.val+1
    omega
  have starts (i : Fin (len+1)) : lift i.castSucc = (liftArc i).castSucc := rfl
  have finishes (i : Fin (len+1)) : lift i.succ = (liftArc i).succ := Fin.ext (Nat.add_succ _ _)
  let v (j : Fin (len+2)) := vertexOrder (point (lift j))
  let index (i : Fin (len+1)) := indexOrder (arc (liftArc i))
  have avoid (i : Fin (len+1)) : indexOrder river ≠ index i := by
    apply indexOrder.injective.ne
    apply arcFresh
    · change lo.val ≤ lo.val+i.val
      omega
    · change lo.val+i.val ≤ hi.val
      have fit := i.isLt
      omega
  have riverStep : PathBefore paths (indexOrder river) (v 0) (v (Fin.last (len+1))) := by
    change PathBefore paths (indexOrder river) (vertexOrder (point (lift 0)))
      (vertexOrder (point (lift (Fin.last (len+1)))))
    rw [liftLow,liftHigh]
    exact ⟨member.mpr (riverOn tallyStart),member.mpr (riverOn tallyEnd),orderedStep
      (increases (show lo.castSucc < hi.succ from orderedBounds.trans_lt (Nat.lt_succ_self _)))⟩
  have detour (i : Fin (len+1)) : PathBefore paths (index i) (v i.castSucc) (v i.succ) := by
    change PathBefore paths (indexOrder (arc (liftArc i))) (vertexOrder (point (lift i.castSucc)))
      (vertexOrder (point (lift i.succ)))
    rw [starts,finishes]
    exact ⟨member.mpr (arcStart _),member.mpr (arcFinish _),orderedStep (increases Fin.castSucc_lt_succ)⟩
  obtain ⟨j,short,bridge,_,_⟩ := OrderedDetour.shorten_indexed v index (indexOrder river) avoid riverStep detour
  have pullStep {i u v} (h : PathBefore paths i u v) :
      Before raw (indexOrder.symm i) (vertexOrder.symm u) (vertexOrder.symm v) := by
    have onU : vertexOrder.symm u ∈ raw (indexOrder.symm i) := by simpa [paths,mem_map_equiv] using h.1
    have onV : vertexOrder.symm v ∈ raw (indexOrder.symm i) := by simpa [paths,mem_map_equiv] using h.2.1
    refine ⟨onU,onV,?_⟩
    let left := vertexOrder.symm u
    let right := vertexOrder.symm v
    have uPoint := on_momentRow.mp onU
    have vPoint := on_momentRow.mp onV
    have lex := h.2.2
    rw [← vertexOrder.apply_symm_apply u,← vertexOrder.apply_symm_apply v] at lex
    have increasing : left.1 < right.1 := by
      have comparison := Prod.Lex.toLex_lt_toLex.mp lex
      refine comparison.resolve_right fun ⟨same,_⟩ => ?_
      have coincides := uPoint.symm.trans ((congrArg (momentPoint layer _) same).trans vPoint)
      exact h.2.2.ne (vertexOrder.symm.injective coincides)
    exact (idxOf_ofFn_at (momentRow_simple _ _) left.1 uPoint).symm ▸
      (idxOf_ofFn_at (momentRow_simple _ _) right.1 vPoint).symm ▸ increasing
  let moved := bridge.mapVertices vertexOrder.symm vertexOrder.symm.injective (fun _ _ _ h => pullStep h)
  exact ⟨j,short.trans (by have fit := hi.isLt; omega),
    ⟨moved.mapPaths indexOrder.symm indexOrder.symm.injective (fun _ _ _ h => h)⟩⟩

/-- In a complete moment block with two slopes separated by a unit,
failure of layer separation creates a full bridge. The rank only
needs the first nonconstant moment for this direction. -/
theorem moment_rows_have_bridge_of_layer_not_separating {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    {layers slopes k : ℕ} (two : 2 ≤ k) (layer : Fin layers → R) (slope : Fin slopes → R)
    {a b : Fin slopes} (different : a ≠ b) (unit : IsUnit (slope a-slope b))
    (fails : ¬ MomentLayerSeparating layer) :
    ∃ j, Nonempty (Bridge (Before (fun i : Fin slopes × (Fin (k-1) → R) =>
      momentRow layer (slope i.1,i.2))) j) := by
  classical
  unfold MomentLayerSeparating at fails
  push Not at fails
  obtain ⟨d,x,increases,initial,onInitial,vanishes⟩ := fails
  obtain ⟨j,_,bridge⟩ := moment_rows_have_bridge_of_zero_increment_sum two layer slope different unit
    x increases initial ⟨0,onInitial⟩ vanishes
  exact ⟨j,bridge⟩

/-- A failed finite layer test creates a bridge at the tested cutoff
in a complete moment block. Only two unit-separated slopes are needed. -/
theorem moment_rows_have_bounded_bridge_of_layer_test_failure {R : Type*}
    [CommRing R] [DecidableEq R] [Fintype R] {layers slopes k cutoff : ℕ} (two : 2 ≤ k)
    (layer : Fin layers → R) (slope : Fin slopes → R)
    {a b : Fin slopes} (different : a ≠ b) (unit : IsUnit (slope a-slope b))
    (fails : ¬ MomentLayerSeparatingThrough layer cutoff) :
    ∃ j, j+2 ≤ cutoff ∧ Nonempty (Bridge (Before (fun i : Fin slopes × (Fin (k-1) → R) =>
      momentRow layer (slope i.1,i.2))) j) := by
  classical
  unfold MomentLayerSeparatingThrough at fails
  push Not at fails
  obtain ⟨d,size,x,increases,initial,onInitial,_,vanishes⟩ := fails
  obtain ⟨j,short,bridge⟩ := moment_rows_have_bridge_of_zero_increment_sum two layer slope different unit
    x increases initial ⟨0,onInitial⟩ vanishes
  exact ⟨j,by omega,bridge⟩

/-- Full exclusion in a complete block with at least two slopes and
unit slope differences implies the finite layer test. -/
theorem moment_layer_test_of_rows_free_through {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    {layers slopes k cutoff : ℕ} (two : 2 ≤ k) (twoSlopes : 2 ≤ slopes)
    (layer : Fin layers → R) (slope : Fin slopes → R)
    (differences : ∀ i j, i ≠ j → IsUnit (slope j-slope i))
    (free : BridgeFree (Before (fun i : Fin slopes × (Fin (k-1) → R) =>
      momentRow layer (slope i.1,i.2))) cutoff) : MomentLayerSeparatingThrough layer cutoff := by
  by_contra fails
  let a : Fin slopes := ⟨0,by omega⟩
  let b : Fin slopes := ⟨1,by omega⟩
  have different : a ≠ b := fun same => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val same)
  obtain ⟨j,size,⟨bridge⟩⟩ := moment_rows_have_bounded_bridge_of_layer_test_failure two layer slope
    different (differences b a different.symm) fails
  exact (free size).false bridge

/-- At a finite cutoff the layer test characterizes full bridge
exclusion in a complete moment block with sufficient rank. -/
theorem moment_rows_free_through_iff_layer_test {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    {layers slopes k cutoff : ℕ} (two : 2 ≤ k) (twoSlopes : 2 ≤ slopes)
    (enough : min (min cutoff layers) slopes ≤ k) (layer : Fin layers → R) (slope : Fin slopes → R)
    (injective : Function.Injective slope) (differences : ∀ i j, i ≠ j → IsUnit (slope j-slope i)) :
    BridgeFree (Before (fun i : Fin slopes × (Fin (k-1) → R) =>
      momentRow layer (slope i.1,i.2))) cutoff ↔ MomentLayerSeparatingThrough layer cutoff :=
  ⟨moment_layer_test_of_rows_free_through two twoSlopes layer slope differences,
    fun separates => moment_rows_full_of_layer_test separates slope injective differences enough⟩

/-- With at least two slopes and enough moments for every possible
slope support, all-size full exclusion is equivalent to separation
of the chosen layer encoding. -/
theorem moment_rows_all_free_iff_layer_separating {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    {layers slopes k : ℕ} (two : 2 ≤ k) (twoSlopes : 2 ≤ slopes) (enough : min layers slopes ≤ k)
    (layer : Fin layers → R) (slope : Fin slopes → R) (injective : Function.Injective slope)
    (differences : ∀ i j, i ≠ j → IsUnit (slope j-slope i)) :
    (∀ d, IsEmpty (Bridge (Before (fun i : Fin slopes × (Fin (k-1) → R) =>
      momentRow layer (slope i.1,i.2))) d)) ↔ MomentLayerSeparating layer := by
  classical
  constructor
  · intro free
    by_contra fails
    let a : Fin slopes := ⟨0,by omega⟩
    let b : Fin slopes := ⟨1,by omega⟩
    have different : a ≠ b := fun same => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val same)
    obtain ⟨j,⟨bridge⟩⟩ :=
      moment_rows_have_bridge_of_layer_not_separating two layer slope different
        (differences b a different.symm) fails
    exact (free j).false bridge
  · intro separates d
    exact moment_rows_full_of_layer_test (separates.through (d+2)) slope injective differences
      ((min_le_min (min_le_right (d+2) layers) le_rfl).trans enough) le_rfl

private theorem weighted_slope_eq_of_moments {ι : Type*} [Fintype ι]
    (weight slope : ι → ℕ) (river : ℕ)
    (meanN : (∑ i, weight i*slope i) = (∑ i, weight i)*river)
    (squareN : (∑ i, weight i*(slope i)^2) = (∑ i, weight i)*river^2)
    (i : ι) (positive : 0 < weight i) : slope i = river := by
  have mean : (∑ i, (weight i:ℤ)*(slope i:ℤ)) = (∑ i, (weight i:ℤ))*(river:ℤ) := by
    exact_mod_cast meanN
  have square : (∑ i, (weight i:ℤ)*(slope i:ℤ)^2) = (∑ i, (weight i:ℤ))*(river:ℤ)^2 := by
    exact_mod_cast squareN
  let variance (i : ι) := (weight i:ℤ)*((slope i:ℤ)-(river:ℤ))^2
  have zero : (∑ i, variance i) = 0 := by
    calc
      _ = ∑ i, ((weight i:ℤ)*(slope i:ℤ)^2 -
          (2*(river:ℤ))*((weight i:ℤ)*(slope i:ℤ)) + (river:ℤ)^2*(weight i:ℤ)) := by
        apply sum_congr rfl
        intro i _
        dsimp only [variance]
        ring
      _ = 0 := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,square,mean]
        ring
  have nonneg (i : ι) : 0 ≤ variance i := by dsimp [variance]; positivity
  have atI : variance i = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i _ => nonneg i).mp zero i (mem_univ _)
  have power : ((slope i:ℤ)-(river:ℤ))^2 = 0 :=
    (mul_eq_zero.mp atI).resolve_left (Int.ofNat_ne_zero.mpr positive.ne')
  rw [pow_two,mul_eq_zero] at power
  exact_mod_cast sub_eq_zero.mp (power.elim id id)

private theorem modular_quadratic_rows_no_bridge {q layers slopes : ℕ} [Fact (Nat.Prime q)]
    (positive : 0 < slopes) (room : layers*slopes^2 < q) (d : ℕ) :
    IsEmpty (Bridge (Before (fun i : Fin slopes × (Fin (3-1) → ZMod q) =>
      momentRow (fun t : Fin layers => (t.val : ZMod q)) ((i.1.val : ZMod q),i.2))) d) := by
  classical
  refine ⟨fun bridge => ?_⟩
  let x (j : Fin (d+2)) := (bridge.vertex j).1.val
  let shift (i : Fin (d+1)) := x i.succ-x i.castSucc
  let total := x (Fin.last (d+1))-x 0
  let arcSlope (i : Fin (d+1)) := (bridge.arc i).1.val
  let riverSlope := bridge.river.1.val
  have increasing : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact momentRow_increases (bridge.arcStep i)
  have shiftZ (i : Fin (d+1)) : ((shift i : ℕ):ℤ) = (x i.succ:ℤ)-x i.castSucc :=
    Int.ofNat_sub (increasing.monotone (Fin.castSucc_le_succ i))
  have ordered : x 0 ≤ x (Fin.last (d+1)) := increasing.monotone (Fin.zero_le _)
  have totalZ : ((total : ℕ):ℤ) = (x (Fin.last (d+1)):ℤ)-x 0 := Int.ofNat_sub ordered
  have shiftSumZ : (∑ i, (shift i:ℤ)) = (total:ℤ) := by
    simp_rw [shiftZ,totalZ]
    exact fin_sum_consecutive_sub fun j => (x j : ℤ)
  have shiftSum : (∑ i, shift i) = total := by exact_mod_cast shiftSumZ
  have totalLe : total ≤ layers := by
    change x (Fin.last (d+1))-x 0 ≤ layers
    exact (Nat.sub_le _ _).trans (bridge.vertex (Fin.last (d+1))).1.isLt.le
  have slopeBound {v r : ℕ} (fits : v ≤ slopes) (one : r = 1 ∨ r = 2) : v^r ≤ slopes^2 := by
    rcases one with rfl | rfl
    · rw [pow_one,pow_two]
      exact fits.trans (Nat.le_mul_of_pos_right _ positive)
    · exact Nat.pow_le_pow_left fits 2
  have momentEquality (r : ℕ) (one : r=1 ∨ r=2) :
      (∑ i, shift i*(arcSlope i)^r) = total*riverSlope^r := by
    let j : Fin (3-1) := ⟨r-1,by omega⟩
    have exp : j.val+1=r := by dsimp [j]; omega
    let coord (i : Fin (d+2)) := (bridge.vertex i).2 j
    have arc (i : Fin (d+1)) : coord i.succ-coord i.castSucc =
        (shift i : ZMod q)*(arcSlope i : ZMod q)^r := by
      have step := momentRow_difference (bridge.arcStep i).1 (bridge.arcStep i).2.1 j
      rw [exp] at step
      rw [show (shift i : ZMod q) = (x i.succ : ZMod q) - (x i.castSucc : ZMod q) from
        Nat.cast_sub (increasing.monotone (Fin.castSucc_le_succ i))]
      exact step
    have river : coord (Fin.last (d+1))-coord 0 = (total:ZMod q)*(riverSlope:ZMod q)^r := by
      have step := momentRow_difference bridge.riverStep.1 bridge.riverStep.2.1 j
      rw [exp] at step
      rw [show (total : ZMod q) = (x (Fin.last (d+1)) : ZMod q) - (x 0 : ZMod q) from Nat.cast_sub ordered]
      exact step
    have casts : ((∑ i, shift i*(arcSlope i)^r : ℕ):ZMod q) = ((total*riverSlope^r : ℕ):ZMod q) := by
      push_cast
      simp_rw [← arc]
      rw [fin_sum_consecutive_sub coord]
      exact river
    have leftFit : (∑ i, shift i*(arcSlope i)^r) < q := by
      calc
        _ ≤ ∑ i, shift i*slopes^2 := sum_le_sum fun i _ =>
          Nat.mul_le_mul_left _ (slopeBound (bridge.arc i).1.isLt.le one)
        _ = total*slopes^2 := by rw [← sum_mul,shiftSum]
        _ ≤ layers*slopes^2 := Nat.mul_le_mul_right _ totalLe
        _ < q := room
    have rightFit : total*riverSlope^r < q :=
      (Nat.mul_le_mul totalLe (slopeBound bridge.river.1.isLt.le one)).trans_lt room
    simpa only [ZMod.val_natCast_of_lt leftFit,ZMod.val_natCast_of_lt rightFit] using congrArg ZMod.val casts
  have mean : (∑ i, shift i*arcSlope i) = (∑ i, shift i)*riverSlope := by
    rw [shiftSum]
    simpa only [pow_one] using momentEquality 1 (Or.inl rfl)
  have square : (∑ i, shift i*(arcSlope i)^2) = (∑ i, shift i)*riverSlope^2 := by
    rw [shiftSum]
    exact momentEquality 2 (Or.inr rfl)
  have firstSlope := weighted_slope_eq_of_moments shift arcSlope riverSlope mean square 0
    (Nat.sub_pos_of_lt (increasing Fin.castSucc_lt_succ))
  have indexEq : (bridge.river).1 = (bridge.arc 0).1 := Fin.ext firstSlope.symm
  have onRiver := bridge.riverStep.1
  have onArc := (bridge.arcStep 0).1
  have rowsEq := momentRow_at_slope onRiver onArc (congrArg (fun i : Fin slopes => (i.val : ZMod q)) indexEq)
  have intercepts := congrArg (fun r : ZMod q × (Fin (3-1) → ZMod q) => r.2) rowsEq
  exact bridge.river_ne_arc 0 (Prod.ext indexEq intercepts)

/-- Two unwrapped slope moments suffice for all-size full exclusion.
Both the layer differences and the first two slope moments are
ordinary nonnegative integers below the prime modulus. -/
theorem prime_quadratic_moment_rows_all_free (q : ℕ) [Fact (Nat.Prime q)] {layers slopes : ℕ}
    (long : 2 ≤ layers) (positive : 0 < slopes) (room : layers*slopes^2 < q) :
    let n := layers*q^2
    let p := slopes*q^2
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ d, IsEmpty (Bridge (Before rows) d)) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  have square : 1 ≤ slopes^2 := Nat.pow_pos positive
  have layerRoom : layers ≤ q := calc
    _ = layers*1 := (mul_one _).symm
    _ ≤ layers*slopes^2 := Nat.mul_le_mul_left _ square
    _ ≤ q := room.le
  have slopeRoom : slopes ≤ q := by
    calc
      _ ≤ slopes^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ positive
      _ ≤ layers*slopes^2 := by
        simpa only [one_mul] using Nat.mul_le_mul_right (slopes^2) (by omega : 1≤layers)
      _ ≤ q := room.le
  let layer (t : Fin layers) : ZMod q := (t.val : ZMod q)
  let slope (i : Fin slopes) : ZMod q := (i.val : ZMod q)
  have distinctSlopes : Function.Injective slope := by
    intro i j equal
    apply Fin.ext
    simpa only [slope,ZMod.val_natCast_of_lt (i.isLt.trans_le slopeRoom),
      ZMod.val_natCast_of_lt (j.isLt.trans_le slopeRoom)] using congrArg ZMod.val equal
  obtain ⟨rows,distinct,valid,free,mass,degrees,caps⟩ :=
    moment_rectangular_rows_of_layer_test q 3 (ZMod.card q) (by decide) long layer
      ((residue_layers_separate layerRoom).through 2) slope distinctSlopes
      (fun i j different => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (distinctSlopes.ne different.symm)))
      (fun _ => True) (fun _ _ _ _ => modular_quadratic_rows_no_bridge positive room _)
  exact ⟨rows,distinct,valid,fun d => free (d+2) trivial le_rfl,mass,degrees,caps⟩

private def packedSlope (base slope : ℕ) : ℕ := slope + base*slope^2

private theorem packed_weighted_slope_moments {ι : Type*} [Fintype ι]
    (weight slope : ι → ℕ) (base river : ℕ) (basePos : 0 < base)
    (leftFit : (∑ i, weight i*slope i) < base)
    (rightFit : (∑ i, weight i)*river < base)
    (packed : (∑ i, weight i*packedSlope base (slope i)) =
      (∑ i, weight i)*packedSlope base river) :
    (∑ i, weight i*slope i) = (∑ i, weight i)*river ∧
    (∑ i, weight i*(slope i)^2) = (∑ i, weight i)*river^2 := by
  have left :
      (∑ i, weight i*packedSlope base (slope i)) =
        (∑ i, weight i*slope i) + base*(∑ i, weight i*(slope i)^2) := by
    simp only [packedSlope, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have right :
      (∑ i, weight i)*packedSlope base river =
        (∑ i, weight i)*river + base*((∑ i, weight i)*river^2) := by
    unfold packedSlope
    ring
  rw [left,right] at packed
  have mean : (∑ i, weight i*slope i) = (∑ i, weight i)*river := by
    have congruence := congrArg (· % base) packed
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt leftFit,Nat.mod_eq_of_lt rightFit]
      using congruence
  refine ⟨mean,?_⟩
  rw [mean] at packed
  exact Nat.eq_of_mul_eq_mul_left basePos (Nat.add_left_cancel packed)

private theorem packedSlope_strictMono (base : ℕ) : StrictMono (packedSlope base) := by
  intro a b order
  unfold packedSlope
  exact Nat.add_lt_add_of_lt_of_le order (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order.le _))

/-- Any positive-weight slope in an exact mean of bounded total weight
equals the slope index of that mean. -/
def BoundedMeanSeparatingSlopes {slopes : ℕ} (weightBound : ℕ) (slope : Fin slopes → ℕ) : Prop :=
  ∀ {arity : ℕ} (weight : Fin arity → ℕ) (arcs : Fin arity → Fin slopes) (river : Fin slopes),
    (∑ i, weight i) ≤ weightBound →
    (∑ i, weight i*slope (arcs i)) = (∑ i, weight i)*slope river →
    ∀ i, 0 < weight i → arcs i = river

private theorem modular_bounded_mean_rows_no_bridge {q layers slopes bound : ℕ} [NeZero q]
    (slope : Fin slopes → ℕ) (slopeBound : ∀ i, slope i ≤ bound) (room : (layers-1)*bound < q)
    (separates : BoundedMeanSeparatingSlopes (layers-1) slope) (d : ℕ) :
    IsEmpty (Bridge (Before (fun i : Fin slopes × (Fin (2-1) → ZMod q) =>
      momentRow (fun t : Fin layers => (t.val:ZMod q)) ((slope i.1:ZMod q), i.2))) d) := by
  classical
  refine ⟨fun bridge => ?_⟩
  let x (j : Fin (d+2)) := (bridge.vertex j).1.val
  let shift (i : Fin (d+1)) := x i.succ-x i.castSucc
  let total := x (Fin.last (d+1))-x 0
  let arcSlope (i : Fin (d+1)) : Fin slopes := (bridge.arc i).1
  let riverSlope := bridge.river.1
  have increasing : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact momentRow_increases (bridge.arcStep i)
  have shiftZ (i : Fin (d+1)) : ((shift i : ℕ):ℤ) = (x i.succ:ℤ)-x i.castSucc :=
    Int.ofNat_sub (increasing.monotone (Fin.castSucc_le_succ i))
  have ordered : x 0 ≤ x (Fin.last (d+1)) := increasing.monotone (Fin.zero_le _)
  have totalZ : ((total : ℕ):ℤ) = (x (Fin.last (d+1)):ℤ)-x 0 := Int.ofNat_sub ordered
  have shiftSumZ : (∑ i, (shift i:ℤ)) = (total:ℤ) := by
    simp_rw [shiftZ,totalZ]
    exact fin_sum_consecutive_sub fun j => (x j : ℤ)
  have shiftSum : (∑ i, shift i) = total := by exact_mod_cast shiftSumZ
  have totalLe : total ≤ layers-1 :=
    (Nat.sub_le _ _).trans (Nat.le_sub_one_of_lt (bridge.vertex (Fin.last (d+1))).1.isLt)
  have weightedBound : (∑ i, shift i*slope (arcSlope i)) ≤ (layers-1)*bound := calc
    _ ≤ ∑ i, shift i*bound := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (slopeBound _)
    _ = total*bound := by rw [← sum_mul,shiftSum]
    _ ≤ _ := Nat.mul_le_mul_right _ totalLe
  let coord (j : Fin (d+2)) := (bridge.vertex j).2 0
  have arc (i : Fin (d+1)) : coord i.succ-coord i.castSucc =
      (shift i:ZMod q)*(slope (arcSlope i):ZMod q) := by
    have step := momentRow_difference (bridge.arcStep i).1 (bridge.arcStep i).2.1 0
    rw [show (shift i:ZMod q) = (x i.succ:ZMod q)-(x i.castSucc:ZMod q) from
      Nat.cast_sub (increasing.monotone (Fin.castSucc_le_succ i))]
    simpa only [Fin.val_zero,zero_add,pow_one] using step
  have river : coord (Fin.last (d+1))-coord 0 =
      (total:ZMod q)*(slope riverSlope:ZMod q) := by
    have step := momentRow_difference bridge.riverStep.1 bridge.riverStep.2.1 0
    rw [show (total:ZMod q) = (x (Fin.last (d+1)):ZMod q)-(x 0:ZMod q) from Nat.cast_sub ordered]
    simpa only [Fin.val_zero,zero_add,pow_one] using step
  have casts : ((∑ i, shift i*slope (arcSlope i) : ℕ):ZMod q) =
      ((total*slope riverSlope : ℕ):ZMod q) := by
    push_cast
    simp_rw [← arc]
    rw [fin_sum_consecutive_sub coord]
    exact river
  have leftFit : (∑ i, shift i*slope (arcSlope i)) < q :=
    weightedBound.trans_lt room
  have rightFit : total*slope riverSlope < q :=
    (Nat.mul_le_mul totalLe (slopeBound _)).trans_lt room
  have integer : (∑ i, shift i*slope (arcSlope i)) = total*slope riverSlope := by
    simpa only [ZMod.val_natCast_of_lt leftFit,ZMod.val_natCast_of_lt rightFit] using congrArg ZMod.val casts
  have indexEq : bridge.river.1 = (bridge.arc 0).1 :=
    (separates shift arcSlope riverSlope (shiftSum.trans_le totalLe)
      (by rw [shiftSum]; exact integer) 0 (Nat.sub_pos_of_lt (increasing Fin.castSucc_lt_succ))).symm
  have onRiver := bridge.riverStep.1
  have onArc := (bridge.arcStep 0).1
  have rowsEq := momentRow_at_slope onRiver onArc
    (congrArg (fun i : Fin slopes => (slope i:ZMod q)) indexEq)
  have intercepts := congrArg (fun r : ZMod q × (Fin (2-1) → ZMod q) => r.2) rowsEq
  exact bridge.river_ne_arc 0 (Prod.ext indexEq intercepts)

/-- Integer slopes that separate every bounded weighted mean give a regular
full-bridge-free rectangular family. The modulus need not be prime. -/
theorem bounded_mean_slope_rows_all_free (q : ℕ) {layers slopes bound : ℕ} (long : 2 ≤ layers)
    (slope : Fin slopes → ℕ) (injective : Function.Injective slope) (slopeBound : ∀ i, slope i ≤ bound)
    (room : (layers-1)*bound < q) (separates : BoundedMeanSeparatingSlopes (layers-1) slope) :
    let n := layers*q
    let p := slopes*q
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ d, IsEmpty (Bridge (Before rows) d)) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  classical
  let : NeZero q := ⟨(Nat.zero_le _ |>.trans_lt room).ne'⟩
  have factorRoom : bound < q :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < layers-1)).trans_lt room
  let layer (t : Fin layers) : ZMod q := (t.val:ZMod q)
  let modulusSlope (i : Fin slopes) : ZMod q := (slope i:ZMod q)
  have slopeFit (i : Fin slopes) : slope i < q :=
    (slopeBound i).trans_lt factorRoom
  have different : Function.Injective modulusSlope := by
    intro i j equal
    apply injective
    simpa only [modulusSlope,ZMod.val_natCast_of_lt (slopeFit i),ZMod.val_natCast_of_lt (slopeFit j)] using
      congrArg ZMod.val equal
  have separated : ∃ first next : Fin layers, ∀ i j, (layer next-layer first)*(modulusSlope j-modulusSlope i) = 0 → i = j := by
    let first : Fin layers := ⟨0,by omega⟩
    let next : Fin layers := ⟨1,by omega⟩
    have gap : layer next-layer first = 1 := by simp [layer,first,next]
    refine ⟨first,next,fun i j zero => different ?_⟩
    rw [gap,one_mul] at zero
    exact (sub_eq_zero.mp zero).symm
  have regular :=
    moment_rectangular_rows_of_slope_test q 2 (ZMod.card q) le_rfl long layer modulusSlope different separated
      (fun _ => True) (fun _ _ _ _ => modular_bounded_mean_rows_no_bridge slope slopeBound room separates _)
  rw [show q^(2-1) = q by simp] at regular
  obtain ⟨rows,distinct,valid,free,mass,degrees,caps⟩ := regular
  exact ⟨rows,distinct,valid,fun d => free (d+2) trivial le_rfl,mass,degrees,caps⟩

/-- Combining the two integer moments in one residue coordinate reduces
the scale of an all-size full-free regular block. The first-moment sum
fits below the encoding base, and the packed sum fits below the modulus.
Consecutive layers differ by a unit even for a composite modulus. -/
theorem packed_quadratic_rows_all_free (q : ℕ) {layers slopes : ℕ}
    (long : 2 ≤ layers)
    (room : layers*(slopes+(layers*slopes+1)*slopes^2) < q) :
    let n := layers*q
    let p := slopes*q
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = layers) ∧
      (∀ d, IsEmpty (Bridge (Before rows) d)) ∧
      (∑ i, (rows i).length) = layers*p ∧
      (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = slopes) ∧ listOutputAverageCaps rows := by
  let base := layers*slopes+1
  let slope (i : Fin slopes) := packedSlope base i.val
  apply bounded_mean_slope_rows_all_free q long slope
    (fun _ _ eq => Fin.ext ((packedSlope_strictMono base).injective eq))
    (fun i => (packedSlope_strictMono base).monotone i.isLt.le)
    ((Nat.mul_le_mul_right _ (Nat.sub_le layers 1)).trans_lt room)
  intro arity weight arcs river totalBound mean i positive
  have totalLe : (∑ j, weight j) ≤ layers := totalBound.trans (Nat.sub_le _ _)
  have leftBound : (∑ j, weight j*(arcs j).val) ≤ layers*slopes := calc
    _ ≤ ∑ j, weight j*slopes := sum_le_sum fun j _ => Nat.mul_le_mul_left _ (arcs j).isLt.le
    _ = (∑ j, weight j)*slopes := by rw [sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ totalLe
  have rightBound : (∑ j, weight j)*river.val ≤ layers*slopes :=
    Nat.mul_le_mul totalLe river.isLt.le
  obtain ⟨first,second⟩ := packed_weighted_slope_moments weight (fun j => (arcs j).val) base river.val
    (Nat.succ_pos _) (leftBound.trans_lt (Nat.lt_succ_self _))
    (rightBound.trans_lt (Nat.lt_succ_self _)) mean
  exact Fin.ext (weighted_slope_eq_of_moments weight (fun j => (arcs j).val) river.val first second i positive)

end OnlineReachabilityPreservers
