import DirectedFlowCutGap.UniformCycleEdgeFactor
import DirectedFlowCutGap.PotentialBandGapCounts
import DirectedFlowCutGap.FloorFrequencyFamily

/-! A cyclic cut from changes in integer prefix buckets. A common
denominator that divides the total permits the same buckets at the seam. -/
namespace DirectedFlowCutGap.WeightedCycleThresholdCut

open scoped NNReal BigOperators
open UniformCycleEdgeFactor (cycle arc indexedArc graphEdges_cycle vertex_eq)

def mass {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (stop : ℕ) : ℕ :=
  ∑ i ∈ Finset.range stop, weights (Fin.ofNat n i)

theorem mass_succ {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (k : ℕ) :
    mass weights (k+1) = mass weights k + weights (Fin.ofNat n k) :=
  Finset.sum_range_succ _ _

theorem mass_add {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (start count : ℕ) :
    mass weights (start+count) = mass weights start+
      ∑ j ∈ Finset.range count, weights (Fin.ofNat n (start+j)) := by
  induction count with
  | zero => simp [mass]
  | succ count ih =>
    rw [Nat.add_succ,mass_succ,ih,Finset.sum_range_succ,Nat.add_assoc]

private theorem period_index {n : ℕ} [NeZero n] (k : ℕ) :
    Fin.ofNat n (n+k) = Fin.ofNat n k := by
  apply Fin.ext
  simp only [Fin.val_ofNat,Nat.add_mod_left]

theorem mass_period {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (k : ℕ) :
    mass weights (n+k) = mass weights n+mass weights k := by
  rw [mass_add]
  simp only [period_index,mass]

private def bucket {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (den phase k : ℕ) : ℕ :=
  (mass weights k+phase)/den

private theorem bucket_period {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (phase k : ℕ)
    (positive : 0 < den) (aligned : den ∣ mass weights n) :
    bucket weights den phase (n+k) = bucket weights den phase k+mass weights n/den := by
  obtain ⟨multiple,total⟩ := aligned
  unfold bucket
  rw [mass_period,total]
  rw [show den*multiple+mass weights k+phase = mass weights k+phase+den*multiple by ac_rfl]
  rw [Nat.add_mul_div_left _ _ positive,Nat.mul_div_cancel_left _ positive]

def cut {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (den phase : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter fun i : Fin n => bucket weights den phase i.val < bucket weights den phase (i.val+1)).map
    (indexedArc n)

theorem cut_actual {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (den phase : ℕ) :
    cut weights den phase ⊆ graphEdges (cycle n) := by
  rw [cut,graphEdges_cycle]
  exact Finset.map_subset_map.mpr (Finset.filter_subset ..)

private theorem cut_arc {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (den phase : ℕ) (i : Fin n) :
    arc i ∈ cut weights den phase ↔ bucket weights den phase i.val < bucket weights den phase (i.val+1) := by
  change indexedArc n i ∈ _ ↔ _
  rw [cut,Finset.mem_map' (indexedArc n)]
  simp

private theorem cut_nat_index {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (phase : ℕ)
    (positive : 0 < den) (aligned : den ∣ mass weights n) (k : ℕ) :
    arc (Fin.ofNat n k) ∈ cut weights den phase ↔
      bucket weights den phase k < bucket weights den phase (k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases inside : k < n
    · rw [cut_arc,Fin.val_ofNat,Nat.mod_eq_of_lt inside]
    · let r := k-n
      have sum : n+r = k := by omega
      have range : r < k := by have := NeZero.pos n; omega
      rw [← sum,period_index,ih r range]
      rw [bucket_period weights phase r positive aligned,Nat.add_assoc n r 1,
        bucket_period weights phase (r+1) positive aligned,Nat.add_lt_add_iff_right]

private theorem bucket_gap {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (phase start count : ℕ)
    (positive : 0 < den) (span : mass weights start+den ≤ mass weights (start+count)) :
    ∃ j < count, bucket weights den phase (start+j) < bucket weights den phase (start+j+1) := by
  have strict : bucket weights den phase start < bucket weights den phase (start+count) := by
    have higher : (mass weights start+phase+den)/den ≤ (mass weights (start+count)+phase)/den :=
      Nat.div_le_div_right (by omega)
    rw [show mass weights start+phase+den = mass weights start+phase+den*1 by simp,
      Nat.add_mul_div_left _ _ positive] at higher
    exact Nat.lt_of_succ_le higher
  contrapose! strict
  clear span
  induction count with
  | zero => simp
  | succ count ih =>
    exact (strict count (Nat.lt_succ_self count)).trans (ih (fun j inside => strict j (Nat.lt_succ_of_lt inside)))

noncomputable def scaledWeight {n : ℕ} (weights : Fin n → ℕ) (den : ℕ) (e : Fin n × Fin n) : ℝ≥0 :=
  (weights e.1 : ℝ≥0)/(den : ℝ≥0)

private theorem path_edge_arc {n : ℕ} [NeZero n] {s t : Fin n} (p : SimplePath (cycle n) s t)
    (i : Fin p.edgeLength) : p.edgeAt i = arc (Fin.ofNat n (s.val+i.val)) := by
  have first := vertex_eq p i.val i.isLt.le
  have offset : s+Fin.ofNat n i.val = Fin.ofNat n (s.val+i.val) := by
    apply Fin.ext
    simp only [Fin.val_ofNat,Fin.val_add,Nat.add_mod_mod]
  have step := p.adjacent i
  change p.vertex i.succ = p.vertex i.castSucc+1 at step
  change (p.vertex i.castSucc,p.vertex i.succ) = _
  rw [step]
  exact congrArg arc (first.trans offset)

theorem cut_valid {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (phase : ℕ)
    (positive : 0 < den) (aligned : den ∣ mass weights n) :
    IsIntegralEdgeCut (cycle n) (cut weights den phase) (edgeThresholdDemands (cycle n) (scaledWeight weights den)) := by
  intro s t demand p
  have pathMass := (coe_le_edgeDistance_iff (cycle n) (scaledWeight weights den) s t 1).mp demand p
  rw [p.edgeWeight_eq_sum] at pathMass
  simp only [scaledWeight,path_edge_arc,arc,← Finset.sum_div,← Nat.cast_sum] at pathMass
  have denPositive : (0 : ℝ≥0) < den := by exact_mod_cast positive
  have enough := (le_div_iff₀ denPositive).mp pathMass
  rw [one_mul] at enough
  have slots : den ≤ ∑ j : Fin p.edgeLength, weights (Fin.ofNat n (s.val+j.val)) := by exact_mod_cast enough
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => weights (Fin.ofNat n (s.val+j))) p.edgeLength] at slots
  have span : mass weights s.val+den ≤ mass weights (s.val+p.edgeLength) := by
    rw [mass_add]
    exact Nat.add_le_add_left slots _
  obtain ⟨j,inside,fired⟩ := bucket_gap weights phase s.val p.edgeLength positive span
  let i : Fin p.edgeLength := ⟨j,inside⟩
  refine ⟨p.edgeAt i,(p.mem_edges _).mpr ⟨i,rfl⟩,?_⟩
  rw [path_edge_arc,cut_nat_index weights phase positive aligned]
  exact fired

private theorem div_jump {den : ℕ} (positive : 0 < den) (start span : ℕ) :
    start/den < (start+span)/den ↔ den ≤ start%den+span := by
  have next : (start+span)/den = (start%den+span)/den+start/den := by
    calc
      _ = (start%den+span+den*(start/den))/den := by
        congr 1
        have split := Nat.mod_add_div start den
        omega
      _ = _ := Nat.add_mul_div_left _ _ positive
  rw [next]
  have interval : 1 ≤ (start%den+span)/den ↔ den ≤ start%den+span := by
    rw [Nat.le_div_iff_mul_le positive,Nat.one_mul]
  rw [← interval]
  omega

private def upperOffsets (den span : ℕ) : Finset (Fin den) :=
  Finset.univ.filter fun offset => den ≤ offset.val+span

private theorem upperOffsets_card (den span : ℕ) : (upperOffsets den span).card = min den span := by
  rw [← Fintype.card_fin (min den span),← Finset.card_univ]
  let index (offset : Fin den) (inside : offset ∈ upperOffsets den span) : Fin (min den span) :=
    ⟨den-1-offset.val,by
      have high := (Finset.mem_filter.mp inside).2
      have room := offset.isLt
      omega⟩
  apply Finset.card_bij index
  · intro _ _
    exact Finset.mem_univ _
  · intro l _ r _ same
    have eq : den-1-l.val = den-1-r.val := congrArg Fin.val same
    apply Fin.ext
    have lRoom := l.isLt
    have rRoom := r.isLt
    omega
  · intro j _
    have small := j.isLt
    let offset : Fin den := ⟨den-1-j.val,by omega⟩
    have high : offset ∈ upperOffsets den span := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change den ≤ den-1-j.val+span
      omega
    refine ⟨offset,high,Fin.ext ?_⟩
    change den-1-(den-1-j.val) = j.val
    omega

/-- Over all denominator-many equally likely phases, an arc is selected
exactly its integer length many times, capped at the phase count. -/
theorem cut_count {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (i : Fin n) (positive : 0 < den) :
    (Finset.univ.filter fun phase : Fin den => arc i ∈ cut weights den phase.val).card = min den (weights i) := by
  have : NeZero den := ⟨positive.ne'⟩
  let shift := Fin.ofNat den (mass weights i.val)
  have residue (phase : Fin den) : (phase+shift).val = (mass weights i.val+phase.val)%den := by
    simp only [shift,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.add_comm]
  have selected (phase : Fin den) : arc i ∈ cut weights den phase.val ↔ phase+shift ∈ upperOffsets den (weights i) := by
    rw [cut_arc]
    simp only [bucket,mass_succ,upperOffsets,Finset.mem_filter,Finset.mem_univ,true_and,residue]
    rw [show Fin.ofNat n i.val = i by apply Fin.ext; simp]
    rw [show mass weights i.val+weights i+phase.val = mass weights i.val+phase.val+weights i by ac_rfl]
    exact div_jump positive _ _
  rw [← upperOffsets_card den (weights i)]
  apply Finset.card_bij (fun phase _ => phase+shift)
  · intro phase inside
    exact (selected phase).mp (Finset.mem_filter.mp inside).2
  · intro a _ b _ same
    exact add_right_cancel same
  · intro offset inside
    refine ⟨offset-shift,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,sub_add_cancel _ _⟩
    exact (selected (offset-shift)).mpr (by simpa only [sub_add_cancel] using inside)

private def prefixTable {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (i : Fin n) : ℕ :=
  mass weights i.val

theorem cut_representative {n den phase : ℕ} [NeZero n] (weights : Fin n → ℕ)
    (positive : 0 < den) (aligned : den ∣ mass weights n) (inRange : phase < den) :
    cut weights den (PotentialBandCut.representative (prefixTable weights) den phase) = cut weights den phase := by
  let potential := prefixTable weights
  let chosen := PotentialBandCut.representative potential den phase
  have stable (i : Fin n) : bucket weights den chosen i.val = bucket weights den phase i.val :=
    PotentialBandCut.band_representative potential positive inRange i
  have after (i : Fin n) : bucket weights den chosen (i.val+1) = bucket weights den phase (i.val+1) := by
    by_cases normal : i.val+1 < n
    · exact stable ⟨i.val+1,normal⟩
    · have seam : i.val+1 = n := by have := i.isLt; omega
      rw [seam]
      change bucket weights den chosen (n+0) = bucket weights den phase (n+0)
      rw [bucket_period weights chosen 0 positive aligned,bucket_period weights phase 0 positive aligned]
      exact congrArg (·+mass weights n/den) (stable (0 : Fin n))
  unfold cut
  apply congrArg (Finset.map (indexedArc n))
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change (bucket weights den chosen i.val < bucket weights den chosen (i.val+1)) ↔ _
  rw [stable i,after i]

private theorem phase_card {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (i : Fin n) (positive : 0 < den) :
    ((Finset.range den).filter fun phase => arc i ∈ cut weights den phase).card = min den (weights i) := by
  rw [← cut_count weights i positive]
  apply Finset.card_bij (fun phase inside => (⟨phase,Finset.mem_range.mp (Finset.mem_filter.mp inside).1⟩ : Fin den))
  · intro phase inside
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp inside).2⟩
  · intro p _ q _ same
    exact congrArg Fin.val same
  · intro f inside
    exact ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr f.isLt,(Finset.mem_filter.mp inside).2⟩,Fin.ext rfl⟩

private theorem gap_total {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (positive : 0 < den) :
    (∑ phase ∈ PotentialBandCut.breaks (prefixTable weights) den,
      PotentialBandCut.gapFrequency (prefixTable weights) den phase) = den := by
  rw [Finset.sum_congr rfl (fun _ inside => PotentialBandCut.gap_frequency_eq positive inside)]
  exact PotentialBandCut.frequency_total _ _

private theorem gap_selected {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (i : Fin n)
    (positive : 0 < den) (aligned : den ∣ mass weights n) :
    (∑ phase ∈ (PotentialBandCut.breaks (prefixTable weights) den).filter (fun phase => arc i ∈ cut weights den phase),
      PotentialBandCut.gapFrequency (prefixTable weights) den phase) = min den (weights i) := by
  rw [Finset.sum_congr rfl (fun _ inside => PotentialBandCut.gap_frequency_eq positive (Finset.mem_filter.mp inside).1),
    ← phase_card weights i positive]
  unfold PotentialBandCut.frequency
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext phase
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨below,_,selected⟩
    exact ⟨below,cut_representative weights positive aligned below ▸ selected⟩
  · rintro ⟨below,selected⟩
    exact ⟨below,(PotentialBandCut.representative_spec _ _ _).1,
      (cut_representative weights positive aligned below).symm ▸ selected⟩

/-- Use the lengths of the intervals between breakpoints to construct the
short uniform list without iterating through the denominator-many phases. -/
def shortFamily {n : ℕ} [NeZero n] (weights : Fin n → ℕ) (den : ℕ) : List (Finset (Fin n × Fin n)) :=
  let potential := prefixTable weights
  (FloorFrequencyFamily.family (PotentialBandCut.breaks potential den) den
    (PotentialBandCut.gapFrequency potential den)).map (cut weights den)

theorem short_horizon {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (positive : 0 < den) :
    0 < (shortFamily weights den).length ∧ (shortFamily weights den).length ≤ 2*(n+1) := by
  have count := FloorFrequencyFamily.horizon (PotentialBandCut.breaks (prefixTable weights) den)
    (PotentialBandCut.gapFrequency (prefixTable weights) den) positive (gap_total weights positive)
  have nonempty : 0 < (PotentialBandCut.breaks (prefixTable weights) den).card :=
    Finset.card_pos.mpr ⟨0,Finset.mem_insert_self ..⟩
  simpa only [shortFamily,List.length_map] using And.intro (nonempty.trans_le count.1)
    (count.2.trans (Nat.mul_le_mul_left 2 (PotentialBandCut.breaks_card (prefixTable weights) den)))

theorem short_valid {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (positive : 0 < den)
    (aligned : den ∣ mass weights n) {X : Finset (Fin n × Fin n)} (included : X ∈ shortFamily weights den) :
    X ⊆ graphEdges (cycle n) ∧ IsIntegralEdgeCut (cycle n) X (edgeThresholdDemands (cycle n) (scaledWeight weights den)) := by
  obtain ⟨phase,_,rfl⟩ := List.mem_map.mp included
  exact ⟨cut_actual weights den phase,cut_valid weights phase positive aligned⟩

theorem short_count {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (positive : 0 < den)
    (aligned : den ∣ mass weights n) (i : Fin n) :
    den*(shortFamily weights den).countP (fun X => decide (arc i ∈ X)) ≤
      2*(shortFamily weights den).length*(weights i) := by
  have quota := FloorFrequencyFamily.event_bound (PotentialBandCut.breaks (prefixTable weights) den)
    (PotentialBandCut.gapFrequency (prefixTable weights) den) positive (gap_total weights positive)
    (fun phase => decide (arc i ∈ cut weights den phase))
  simp only [decide_eq_true_eq] at quota
  rw [gap_selected weights i positive aligned] at quota
  unfold shortFamily
  simp only [List.countP_map,Function.comp_def,List.length_map]
  exact quota.trans (Nat.mul_le_mul_left _ (min_le_right _ _))

theorem short_marginal {n den : ℕ} [NeZero n] (weights : Fin n → ℕ) (positive : 0 < den)
    (aligned : den ∣ mass weights n) (i : Fin n) :
    let family := shortFamily weights den
    ((family.countP (fun X => decide (arc i ∈ X)) : ℕ) : ℝ≥0)/family.length ≤
      2*scaledWeight weights den (arc i) := by
  let family := shortFamily weights den
  let count := family.countP (fun X => decide (arc i ∈ X))
  have denPositive : (0 : ℝ≥0) < den := by exact_mod_cast positive
  have familyPositive : (0 : ℝ≥0) < family.length := by exact_mod_cast (short_horizon weights positive).1
  have cross : (den : ℝ≥0)*count ≤ 2*(family.length : ℝ≥0)*(weights i : ℝ≥0) := by
    exact_mod_cast short_count weights positive aligned i
  have bound : (count : ℝ≥0) ≤ 2*(family.length : ℝ≥0)*(weights i : ℝ≥0)/den :=
    (le_div_iff₀ denPositive).2 (by simpa only [mul_comm (count : ℝ≥0)] using cross)
  apply (div_le_iff₀ familyPositive).2
  exact bound.trans_eq (by simp only [scaledWeight,arc,div_eq_mul_inv]; ring)

end DirectedFlowCutGap.WeightedCycleThresholdCut
