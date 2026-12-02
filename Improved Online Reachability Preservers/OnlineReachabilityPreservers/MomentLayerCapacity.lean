import Mathlib.FieldTheory.ChevalleyWarning
import OnlineReachabilityPreservers.PrimeMomentFullRows

/-! The layer-separation condition has an exact width bound in prime characteristic. -/

namespace OnlineReachabilityPreservers

open Finset MvPolynomial

/-- Starting a suffix at the earliest selected adjacent step puts its
first step in the selection tested by layer separation. -/
theorem MomentLayerSeparating.adjacent_sum_ne_zero {K : Type*} [AddCommGroup K] {m : ℕ}
    {layer : Fin (m+1) → K} (separates : MomentLayerSeparating layer)
    (selected : Finset (Fin m)) (nonempty : selected.Nonempty) :
    (∑ i ∈ selected, (layer i.succ-layer i.castSucc)) ≠ 0 := by
  let a := selected.min' nonempty
  have aMem : a ∈ selected := min'_mem selected nonempty
  have least {i} (on : i ∈ selected) : a.val ≤ i.val := min'_le selected i on
  let d := m-a.val-1
  have dEq : d+1 = m-a.val := by dsimp [d]; omega
  let x (j : Fin (d+2)) : Fin (m+1) := ⟨a.val+j.val, by
    have fit := j.isLt
    omega⟩
  have xMono : StrictMono x := by
    intro i j smaller
    change a.val+i.val < a.val+j.val
    exact Nat.add_lt_add_left smaller _
  let y : Fin (d+1) ↪ Fin m :=
    ⟨fun j => ⟨a.val+j.val, by have fit := j.isLt; omega⟩,
      fun _ _ equal => Fin.ext (Nat.add_left_cancel (congrArg Fin.val equal))⟩
  let chosen : Finset (Fin (d+1)) := univ.filter (fun j => y j ∈ selected)
  have first : 0 ∈ chosen := by
    have firstEq : y 0 = a := by
      apply Fin.ext
      change a.val + 0 = a.val
      omega
    simp [chosen,firstEq,aMem]
  have lists : chosen.map y = selected := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,on,rfl⟩
      exact (mem_filter.mp on).2
    · intro on
      let j : Fin (d+1) := ⟨i.val-a.val, by
        have h := i.isLt
        have low := least on
        omega⟩
      have equal : y j = i := Fin.ext (Nat.add_sub_of_le (least on))
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,equal.symm ▸ on⟩,equal⟩
  have steps (j : Fin (d+1)) :
      x j.succ = (y j).succ ∧ x j.castSucc = (y j).castSucc :=
    ⟨Fin.ext (Nat.add_succ _ _),rfl⟩
  rw [← lists,sum_map]
  simpa only [steps] using separates d x xMono chosen first

/-- More than e(b-1) vectors over the prime field of order b admit a
nonempty zero-sum subsequence. Apply Chevalley–Warning to one
degree-(b-1) polynomial equation for each coordinate. -/
private theorem prime_vector_exists_zero_sum {b e m : ℕ} [Fact (Nat.Prime b)]
    (vectors : Fin m → Fin e → ZMod b) (many : e*(b-1)<m) :
    ∃ selected : Finset (Fin m), selected.Nonempty ∧ (∑ i ∈ selected, vectors i) = 0 := by
  classical
  have prime : Nat.Prime b := Fact.out
  let poly (j : Fin e) : MvPolynomial (Fin m) (ZMod b) :=
    ∑ i, vectors i j • X i^(b-1)
  have degree (j : Fin e) : (poly j).totalDegree ≤ b-1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le
  have low : (∑ j, (poly j).totalDegree) < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    calc
      _ ≤ ∑ _ : Fin e, (b-1) := sum_le_sum (fun j _ => degree j)
      _ = e*(b-1) := by simp
      _ < m := many
  let Roots := {x : Fin m → ZMod b // ∀ j, eval x (poly j) = 0}
  have exponent : b-1 ≠ 0 := (Nat.sub_pos_of_lt prime.one_lt).ne'
  let origin : Roots := ⟨0, by intro j; simp [poly,exponent]⟩
  have positive : 0<Fintype.card Roots := @Fintype.card_pos _ _ ⟨origin⟩
  have divisible : b ∣ Fintype.card Roots := by
    convert char_dvd_card_solutions_of_fintype_sum_lt b low using 2
  obtain ⟨solution,away⟩ :=
    Fintype.exists_ne_of_one_lt_card (prime.one_lt.trans_le (Nat.le_of_dvd positive divisible)) origin
  let selected := univ.filter (fun i => solution.val i ≠ 0)
  have nonempty : selected.Nonempty := by
    rw [← Subtype.coe_ne_coe,Function.ne_iff] at away
    obtain ⟨i,hi⟩ := away
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨selected,nonempty,?_⟩
  ext j
  simpa [poly,selected,sum_filter,ZMod.pow_card_sub_one] using solution.property j

/-- Any separating layer encoding in a vector space of dimension e
over the prime field of order b has at most e(b-1)+1 layers. -/
theorem MomentLayerSeparating.width_le_of_basis {b e layers : ℕ} [Fact (Nat.Prime b)]
    {K : Type*} [AddCommGroup K] [Module (ZMod b) K]
    (basis : Module.Basis (Fin e) (ZMod b) K) {layer : Fin layers → K}
    (separates : MomentLayerSeparating layer) : layers≤e*(b-1)+1 := by
  cases layers with
  | zero => omega
  | succ m =>
    by_contra! large
    let step (i : Fin m) := layer i.succ-layer i.castSucc
    obtain ⟨selected,nonempty,zero⟩ :=
      prime_vector_exists_zero_sum (fun i => basis.equivFun (step i)) (by omega : e*(b-1)<m)
    have vanishing : (∑ i ∈ selected, step i) = 0 := by
      apply basis.equivFun.injective
      simpa only [map_sum,map_zero] using zero
    exact separates.adjacent_sum_ne_zero selected nonempty vanishing

/-- The basis encoding attains the exact width bound for the
layer-separation condition in any finite-dimensional prime-field space. -/
theorem exists_momentLayerSeparating_iff_of_basis {b e layers : ℕ} [Fact (Nat.Prime b)]
    {K : Type*} [AddCommGroup K] [Module (ZMod b) K]
    (basis : Module.Basis (Fin e) (ZMod b) K) :
    (∃ layer : Fin layers → K, MomentLayerSeparating layer) ↔ layers≤e*(b-1)+1 := by
  refine ⟨fun ⟨_, separates⟩ => separates.width_le_of_basis basis, fun room => ?_⟩
  exact ⟨_, momentLayerSeparating_of_basis basis room⟩

/-- A field of order b^e admits the separating layer encoding exactly
up to e(b-1)+1 layers. The upper bound is for this encoding condition. -/
theorem exists_momentLayerSeparating_galoisField_iff (b e layers : ℕ) [Fact (Nat.Prime b)]
    (positive : 0<e) :
    (∃ layer : Fin layers → GaloisField b e, MomentLayerSeparating layer) ↔ layers≤e*(b-1)+1 := by
  let basis := Module.finBasisOfFinrankEq (ZMod b) (GaloisField b e) (GaloisField.finrank b positive.ne')
  exact exists_momentLayerSeparating_iff_of_basis basis

/-- Above the separating capacity, the complete moment rows with two
distinct slopes of a finite field contain a full bridge at any rank
with a first nonconstant moment. -/
theorem galoisField_moment_rows_have_bridge_of_layer_excess
    (b e layers slopes k : ℕ) [Fact (Nat.Prime b)] [DecidableEq (GaloisField b e)]
    (positive : 0 < e) (two : 2 ≤ k) (twoSlopes : 2 ≤ slopes)
    (layer : Fin layers → GaloisField b e) (slope : Fin slopes → GaloisField b e)
    (injective : Function.Injective slope) (excess : e*(b-1)+1 < layers) :
    ∃ j, Nonempty (Bridge (SourceAudit.BeforeIn
      (fun i : Fin slopes × (Fin (k-1) → GaloisField b e) => momentRow layer (slope i.1,i.2))) j) := by
  let : Fintype (GaloisField b e) := Fintype.ofFinite _
  let first : Fin slopes := ⟨0,by omega⟩
  let next : Fin slopes := ⟨1,by omega⟩
  have distinct : first ≠ next := fun h => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)
  have unit : IsUnit (slope first-slope next) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (injective.ne distinct))
  have fails : ¬ MomentLayerSeparating layer := fun separates =>
    (not_le_of_gt excess) ((exists_momentLayerSeparating_galoisField_iff b e layers positive).mp ⟨layer,separates⟩)
  exact moment_rows_have_bridge_of_layer_not_separating two layer slope distinct unit fails

/-- With enough moments for the possible slope supports, the same
capacity is an exact all-size full-bridge threshold for complete
moment blocks with at least two distinct slopes. -/
theorem exists_all_free_moment_rows_galoisField_iff
    (b e layers slopes k : ℕ) [Fact (Nat.Prime b)] [DecidableEq (GaloisField b e)]
    (positive : 0 < e) (two : 2 ≤ k) (twoSlopes : 2 ≤ slopes) (enough : min layers slopes ≤ k)
    (slope : Fin slopes → GaloisField b e) (injective : Function.Injective slope) :
    (∃ layer : Fin layers → GaloisField b e, ∀ d, IsEmpty (Bridge (SourceAudit.BeforeIn
      (fun i : Fin slopes × (Fin (k-1) → GaloisField b e) => momentRow layer (slope i.1,i.2))) d)) ↔
        layers ≤ e*(b-1)+1 := by
  let : Fintype (GaloisField b e) := Fintype.ofFinite _
  refine Iff.trans ?_ (exists_momentLayerSeparating_galoisField_iff b e layers positive)
  refine exists_congr fun layer => moment_rows_all_free_iff_layer_separating
    two twoSlopes enough layer slope injective ?_
  intro i j distinct
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (injective.ne distinct.symm))

end OnlineReachabilityPreservers
