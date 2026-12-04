import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! Bound the loss from removing light arcs by the sum of the heaviest
removed outgoing arc at each vertex. A simple path visits each tail once. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

noncomputable section

open scoped NNReal ENNReal BigOperators
open WeakDecomposition
attribute [local instance] Classical.propDecidable

def lightWeight {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : ℝ≥0) (e : Fin n × Fin n) : ℝ≥0 :=
  let actual := actualEdgeWeight G w e
  if actual ≤ cutoff then actual else 0

private def outgoingLightMax {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : ℝ≥0) (u : Fin n) : ℝ≥0 :=
  Finset.univ.sup fun v => lightWeight G w cutoff (u,v)

def outgoingLightLoss {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (cutoff : ℝ≥0) : ℝ≥0 :=
  ∑ u : Fin n, outgoingLightMax G w cutoff u

def outgoingLightTails {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : ℝ≥0) : Finset (Fin n) :=
  Finset.univ.filter fun u => 0<outgoingLightMax G w cutoff u

private theorem outgoingLightMax_le {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : ℝ≥0) (u : Fin n) : outgoingLightMax G w cutoff u ≤ cutoff := by
  apply Finset.sup_le
  intro v _
  unfold lightWeight
  dsimp only
  split
  · assumption
  · exact bot_le

theorem outgoing_light_loss_le {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (cutoff : ℝ≥0) :
    outgoingLightLoss G w cutoff ≤ (n : ℝ≥0)*cutoff := by
  calc
    _ ≤ ∑ _u : Fin n, cutoff := Finset.sum_le_sum fun u _ => outgoingLightMax_le G w cutoff u
    _ = _ := by simp [nsmul_eq_mul]

theorem outgoing_light_loss_le_active_tails {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : ℝ≥0) :
    outgoingLightLoss G w cutoff ≤ ((outgoingLightTails G w cutoff).card : ℝ≥0)*cutoff := by
  let tails := outgoingLightTails G w cutoff
  have sum_eq : (∑ u ∈ tails, outgoingLightMax G w cutoff u)=outgoingLightLoss G w cutoff := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ absent
    have nonpos : outgoingLightMax G w cutoff u≤0 := le_of_not_gt (fun positive =>
      absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,positive⟩))
    exact le_antisymm nonpos bot_le
  rw [← sum_eq]
  calc
    _ ≤ ∑ _u ∈ tails, cutoff := Finset.sum_le_sum fun u _ => outgoingLightMax_le G w cutoff u
    _ = _ := by simp [tails,nsmul_eq_mul]

/-- The dropped length of an arc when its removal threshold is chosen
at its tail. -/
def tailLightWeight {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : Fin n → ℝ≥0) (e : Fin n × Fin n) : ℝ≥0 :=
  lightWeight G w (cutoff e.1) e

def tailLightLoss {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : Fin n → ℝ≥0) : ℝ≥0 :=
  ∑ u : Fin n, outgoingLightMax G w (cutoff u) u

theorem tail_light_loss_le_selected {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : Fin n → ℝ≥0) (tails : Finset (Fin n))
    (outside : ∀ u ∉ tails, ∀ v, tailLightWeight G w cutoff (u,v) = 0) :
    tailLightLoss G w cutoff ≤ ∑ u ∈ tails, cutoff u := by
  have same : (∑ u ∈ tails, outgoingLightMax G w (cutoff u) u) = tailLightLoss G w cutoff := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ absent
    apply le_antisymm _ bot_le
    apply Finset.sup_le
    intro v _
    exact (outside u absent v).le
  rw [← same]
  exact Finset.sum_le_sum fun u _ => outgoingLightMax_le G w (cutoff u) u

theorem light_weight_le_outgoing_loss {n : ℕ} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : ℝ≥0) (e : Fin n × Fin n) :
    lightWeight G w cutoff e ≤ outgoingLightLoss G w cutoff := by
  have tail : lightWeight G w cutoff e ≤ outgoingLightMax G w cutoff e.1 :=
    Finset.le_sup (f := fun v => lightWeight G w cutoff (e.1,v)) (Finset.mem_univ e.2)
  refine tail.trans ?_
  unfold outgoingLightLoss
  exact Finset.single_le_sum (f := outgoingLightMax G w cutoff) (fun _ _ => bot_le) (Finset.mem_univ e.1)

theorem edge_path_tail_light_loss_le {n : ℕ} {G : Digraph (Fin n)} {s t : Fin n} (p : SimplePath G s t)
    (w : Fin n × Fin n → ℝ≥0) (cutoff : Fin n → ℝ≥0) :
    p.edgeWeight (tailLightWeight G w cutoff) ≤ tailLightLoss G w cutoff := by
  let tail (i : Fin p.edgeLength) : Fin n := (p.edgeAt i).1
  have distinct : Function.Injective tail := by
    intro i j same
    have sides : i.castSucc=j.castSucc := p.injective same
    exact Fin.ext (congrArg (fun k : Fin (p.edgeLength+1) => k.val) sides)
  rw [p.edgeWeight_eq_sum]
  calc
    _ ≤ ∑ i : Fin p.edgeLength, outgoingLightMax G w (cutoff (tail i)) (tail i) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.le_sup (f:=fun v => lightWeight G w (cutoff (tail i)) (tail i,v)) (Finset.mem_univ (p.edgeAt i).2)
    _ = ∑ u ∈ Finset.univ.image tail, outgoingLightMax G w (cutoff u) u :=
      (Finset.sum_image (f := fun u => outgoingLightMax G w (cutoff u) u) (g := tail) (fun i _ j _ h => distinct h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem edge_path_light_loss_le {n : ℕ} {G : Digraph (Fin n)} {s t : Fin n} (p : SimplePath G s t)
    (w : Fin n × Fin n → ℝ≥0) (cutoff : ℝ≥0) :
    p.edgeWeight (lightWeight G w cutoff) ≤ outgoingLightLoss G w cutoff :=
  edge_path_tail_light_loss_le p w (fun _ => cutoff)

/-- Candidate thresholds are the required common floor and the actual
lengths in this row. -/
def tailCutoffCandidates {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) (u : Fin n) : Finset ℝ≥0 :=
  insert minimum (Finset.univ.image fun v => actualEdgeWeight G w (u,v))

theorem tailCutoffCandidates_card {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) (u : Fin n) : (tailCutoffCandidates G w minimum u).card ≤ n+1 := by
  unfold tailCutoffCandidates
  refine (Finset.card_insert_le _ _).trans ?_
  exact Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1

/-- Lower each threshold to the common floor or the largest discarded
actual length in its row, whichever is larger. -/
def canonicalTailCutoff {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) (cutoff : Fin n → ℝ≥0) (u : Fin n) : ℝ≥0 :=
  max minimum (outgoingLightMax G w (cutoff u) u)

theorem canonicalTailCutoff_mem {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) (cutoff : Fin n → ℝ≥0) (u : Fin n) :
    canonicalTailCutoff G w minimum cutoff u ∈ tailCutoffCandidates G w minimum u := by
  by_cases floor : outgoingLightMax G w (cutoff u) u ≤ minimum
  · simp [canonicalTailCutoff, tailCutoffCandidates, max_eq_left floor]
  have positive : 0 < outgoingLightMax G w (cutoff u) u := bot_le.trans_lt (lt_of_not_ge floor)
  obtain ⟨v,_,attained⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨u,Finset.mem_univ u⟩
    (fun v => lightWeight G w (cutoff u) (u,v))
  change outgoingLightMax G w (cutoff u) u = lightWeight G w (cutoff u) (u,v) at attained
  have dropped : actualEdgeWeight G w (u,v) ≤ cutoff u := by
    by_contra retained
    have isZero : outgoingLightMax G w (cutoff u) u = 0 := by
      simpa [lightWeight, retained] using attained
    exact (ne_of_gt positive) isZero
  rw [canonicalTailCutoff, max_eq_right (le_of_lt (lt_of_not_ge floor)), attained]
  simp only [lightWeight, dropped, ite_true, tailCutoffCandidates, Finset.mem_insert]
  exact Or.inr (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)

theorem tailLightWeight_canonicalTailCutoff {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) (cutoff : Fin n → ℝ≥0) (floor : ∀ u, minimum ≤ cutoff u) :
    tailLightWeight G w (canonicalTailCutoff G w minimum cutoff) = tailLightWeight G w cutoff := by
  funext e
  have decreases : canonicalTailCutoff G w minimum cutoff e.1 ≤ cutoff e.1 :=
    max_le (floor e.1) (outgoingLightMax_le G w (cutoff e.1) e.1)
  by_cases dropped : actualEdgeWeight G w e ≤ cutoff e.1
  · have seen : lightWeight G w (cutoff e.1) e ≤ outgoingLightMax G w (cutoff e.1) e.1 :=
      Finset.le_sup (f := fun v => lightWeight G w (cutoff e.1) (e.1,v)) (Finset.mem_univ e.2)
    have remove : actualEdgeWeight G w e ≤ canonicalTailCutoff G w minimum cutoff e.1 :=
      (by simpa [lightWeight, dropped] using seen : actualEdgeWeight G w e ≤ outgoingLightMax G w (cutoff e.1) e.1).trans
        (le_max_right _ _)
    simp [tailLightWeight, lightWeight, dropped, remove]
  · have keep : ¬ actualEdgeWeight G w e ≤ canonicalTailCutoff G w minimum cutoff e.1 :=
      fun smaller => dropped (smaller.trans decreases)
    simp [tailLightWeight, lightWeight, dropped, keep]

theorem tailLightLoss_canonicalTailCutoff {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) (cutoff : Fin n → ℝ≥0) (floor : ∀ u, minimum ≤ cutoff u) :
    tailLightLoss G w (canonicalTailCutoff G w minimum cutoff) = tailLightLoss G w cutoff := by
  have same := tailLightWeight_canonicalTailCutoff G w minimum cutoff floor
  unfold tailLightLoss
  apply Finset.sum_congr rfl
  intro u _
  unfold outgoingLightMax
  exact congrArg (fun f : Fin n → ℝ≥0 => Finset.univ.sup f)
    (funext fun v => congrFun same (u,v))

def TailBudgetCertificate {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) (cutoff : Fin n → ℝ≥0) : Prop :=
  let capped e := min 1 (w e)
  let loss := tailLightLoss G capped cutoff
  (∀ u, minimum ≤ cutoff u) ∧ loss ≤ 1/4 ∧
    totalEdgeWeight G capped ≤ (1-loss)*totalEdgeWeight G w + ∑ e, tailLightWeight G capped cutoff e

/-- Whenever real thresholds give a valid budget certificate, one of
the finite row profiles gives exactly the same removed lengths. -/
theorem tailBudgetCertificate_finite {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) :
    (∃ cutoff, TailBudgetCertificate G w minimum cutoff) ↔
      ∃ cutoff, (∀ u, cutoff u ∈ tailCutoffCandidates G (fun e => min 1 (w e)) minimum u) ∧
        TailBudgetCertificate G w minimum cutoff := by
  constructor
  · rintro ⟨cutoff, floor, loss, mass⟩
    let capped e := min 1 (w e)
    let snapped := canonicalTailCutoff G capped minimum cutoff
    have exactWeights := tailLightWeight_canonicalTailCutoff G capped minimum cutoff floor
    have exactLoss := tailLightLoss_canonicalTailCutoff G capped minimum cutoff floor
    refine ⟨snapped, canonicalTailCutoff_mem G capped minimum cutoff, fun _ => le_max_left _ _, ?_, ?_⟩
    · rw [exactLoss]
      exact loss
    · change totalEdgeWeight G capped ≤
        (1-tailLightLoss G capped snapped)*totalEdgeWeight G w + ∑ e, tailLightWeight G capped snapped e
      rw [exactLoss, exactWeights]
      exact mass
  · rintro ⟨cutoff, _, certificate⟩
    exact ⟨cutoff, certificate⟩

/-- Largest dropped actual weight in one row. -/
def tailBudgetRowLoss {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (u : Fin n) (cutoff : ℝ≥0) : ℝ≥0 :=
  outgoingLightMax G w cutoff u

theorem tailBudgetRowLoss_mono {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (u : Fin n) : Monotone (tailBudgetRowLoss G w u) := by
  intro low high incl
  unfold tailBudgetRowLoss outgoingLightMax
  apply Finset.sup_mono_fun
  intro v _
  by_cases dropped : actualEdgeWeight G w (u,v) ≤ low
  · simp [lightWeight, dropped, dropped.trans incl]
  · simp [lightWeight, dropped]

/-- The dropped mass in a row minus its contribution to the required
budget for rescaling. Scores can be negative. -/
def tailBudgetRowGain {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (budget : ℝ≥0) (u : Fin n) (cutoff : ℝ≥0) : ℝ :=
  (∑ v : Fin n, (lightWeight G w cutoff (u,v) : ℝ)) -
    (budget : ℝ) * (tailBudgetRowLoss G w u cutoff : ℝ)

def tailBudgetRowCandidates {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum cap : ℝ≥0) (u : Fin n) : Finset ℝ≥0 :=
  (tailCutoffCandidates G w minimum u).filter fun cutoff =>
    minimum ≤ cutoff ∧ tailBudgetRowLoss G w u cutoff ≤ cap

theorem tailBudgetRowCandidates_card {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum cap : ℝ≥0) (u : Fin n) :
    (tailBudgetRowCandidates G w minimum cap u).card ≤ n+1 :=
  (Finset.card_filter_le ..).trans (tailCutoffCandidates_card G w minimum u)

theorem tailBudgetRowCandidates_nonempty_iff {n : Nat} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (minimum cap : ℝ≥0) (u : Fin n) :
    (tailBudgetRowCandidates G w minimum cap u).Nonempty ↔
      tailBudgetRowLoss G w u minimum ≤ cap := by
  constructor
  · rintro ⟨candidate, hc⟩
    obtain ⟨floor, bounded⟩ := (Finset.mem_filter.mp hc).2
    exact (tailBudgetRowLoss_mono G w u floor).trans bounded
  · intro bounded
    exact ⟨minimum, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., le_rfl, bounded⟩⟩

theorem tailBudgetRowCandidates_total_card {n : Nat} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (minimum : ℝ≥0) (caps : Fin n → ℝ≥0) :
    (∑ u, (tailBudgetRowCandidates G w minimum (caps u) u).card) ≤ n*(n+1) := by
  calc
    _ ≤ ∑ _u : Fin n, (n+1) :=
      Finset.sum_le_sum fun u _ => tailBudgetRowCandidates_card G w minimum (caps u) u
    _ = _ := by simp

theorem tail_budget_mass_iff_row_gain {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (cutoff : Fin n → ℝ≥0) (bounded : tailLightLoss G (fun e => min 1 (w e)) cutoff ≤ 1) :
    let capped e := min 1 (w e)
    let W := totalEdgeWeight G w
    (totalEdgeWeight G capped ≤ (1-tailLightLoss G capped cutoff)*W +
        ∑ e, tailLightWeight G capped cutoff e) ↔
    ((totalEdgeWeight G capped : ℝ) - (W : ℝ) ≤
        ∑ u, tailBudgetRowGain G capped W u (cutoff u)) := by
  dsimp only
  let capped e := min 1 (w e)
  let W := totalEdgeWeight G w
  let loss := tailLightLoss G capped cutoff
  let removed := ∑ e, tailLightWeight G capped cutoff e
  change (totalEdgeWeight G capped ≤ (1-loss)*W+removed) ↔
    ((totalEdgeWeight G capped : ℝ) - (W : ℝ) ≤
      ∑ u, tailBudgetRowGain G capped W u (cutoff u))
  have rowSum : (∑ u, tailBudgetRowGain G capped W u (cutoff u)) =
      (removed : ℝ) - (W : ℝ) * (loss : ℝ) := by
    unfold tailBudgetRowGain
    rw [Finset.sum_sub_distrib, ← Fintype.sum_prod_type', ← Finset.mul_sum]
    simp only [loss, removed, tailLightLoss, NNReal.coe_sum]
    rfl
  rw [rowSum, ← NNReal.coe_le_coe]
  have scaleReal := NNReal.coe_sub (show loss ≤ 1 from bounded)
  rw [NNReal.coe_add, NNReal.coe_mul, scaleReal, NNReal.coe_one, sub_mul, one_mul]
  rw [mul_comm (loss : ℝ) (W : ℝ)]
  constructor <;> intro h <;> linarith only [h]

/-- With a cap for each row and total caps at most one quarter, select a
maximum-scoring candidate independently in each row. The selected
profile gives a certificate exactly when one exists under these caps. -/
theorem tailBudgetCertificate_best_rows {n : Nat} (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0)
    (minimum : ℝ≥0) (caps : Fin n → ℝ≥0) (capSum : (∑ u, caps u) ≤ 1/4)
    (floorFits : ∀ u, tailBudgetRowLoss G (fun e => min 1 (w e)) u minimum ≤ caps u) :
    let capped e := min 1 (w e)
    let W := totalEdgeWeight G w
    ∃ chosen, (∀ u, chosen u ∈ tailBudgetRowCandidates G capped minimum (caps u) u) ∧
      (∀ u candidate, candidate ∈ tailBudgetRowCandidates G capped minimum (caps u) u →
        tailBudgetRowGain G capped W u candidate ≤ tailBudgetRowGain G capped W u (chosen u)) ∧
      (TailBudgetCertificate G w minimum chosen ↔ ∃ cutoff, TailBudgetCertificate G w minimum cutoff ∧
        ∀ u, tailBudgetRowLoss G capped u (cutoff u) ≤ caps u) := by
  classical
  dsimp only
  let capped e := min 1 (w e)
  let W := totalEdgeWeight G w
  let candidates u := tailBudgetRowCandidates G capped minimum (caps u) u
  choose chosen member maximal using fun u : Fin n =>
    (candidates u).exists_max_image (tailBudgetRowGain G capped W u)
      ((tailBudgetRowCandidates_nonempty_iff G capped minimum (caps u) u).mpr (floorFits u))
  have chosenProps (u : Fin n) :
      minimum ≤ chosen u ∧ tailBudgetRowLoss G capped u (chosen u) ≤ caps u :=
    (Finset.mem_filter.mp (member u)).2
  have lossBound : tailLightLoss G capped chosen ≤ 1/4 :=
    (Finset.sum_le_sum fun u _ => (chosenProps u).2).trans capSum
  refine ⟨chosen, member, maximal, ?_⟩
  constructor
  · intro cert
    exact ⟨chosen, cert, fun u => (chosenProps u).2⟩
  rintro ⟨cutoff, ⟨floor, loss, budget⟩, rowBound⟩
  let snapped := canonicalTailCutoff G capped minimum cutoff
  have same := tailLightWeight_canonicalTailCutoff G capped minimum cutoff floor
  have rowEq (u : Fin n) (v : Fin n) :
      lightWeight G capped (snapped u) (u,v) = lightWeight G capped (cutoff u) (u,v) :=
    congrFun same (u,v)
  have lossEq (u : Fin n) : tailBudgetRowLoss G capped u (snapped u) =
      tailBudgetRowLoss G capped u (cutoff u) := by
    unfold tailBudgetRowLoss outgoingLightMax
    rw [show (fun v => lightWeight G capped (snapped u) (u,v)) =
        (fun v => lightWeight G capped (cutoff u) (u,v)) from funext (rowEq u)]
  have gainEq (u : Fin n) : tailBudgetRowGain G capped W u (snapped u) =
      tailBudgetRowGain G capped W u (cutoff u) := by
    simp only [tailBudgetRowGain, lossEq u, rowEq u]
  have snappedMem (u : Fin n) : snapped u ∈ candidates u := by
    refine Finset.mem_filter.mpr ⟨canonicalTailCutoff_mem G capped minimum cutoff u, le_max_left _ _, ?_⟩
    rw [lossEq u]
    exact rowBound u
  have gainLe (u : Fin n) : tailBudgetRowGain G capped W u (cutoff u) ≤
      tailBudgetRowGain G capped W u (chosen u) := by
    rw [← gainEq u]
    exact maximal u (snapped u) (snappedMem u)
  have quarter_le_one : (1/4 : ℝ≥0) ≤ 1 :=
    div_le_self zero_le (by exact_mod_cast (show (1 : Nat) ≤ 4 by decide))
  have cutoffGain := (tail_budget_mass_iff_row_gain G w cutoff (loss.trans quarter_le_one)).mp budget
  refine ⟨fun u => (chosenProps u).1, lossBound, ?_⟩
  exact (tail_budget_mass_iff_row_gain G w chosen (lossBound.trans quarter_le_one)).mpr
    (cutoffGain.trans (Finset.sum_le_sum fun u _ => gainLe u))

/-- If clipping saves no mass and each row has at most `bound`
positive arcs of weight at most a quarter, the rescaling certificate
can fail even before searching thresholds. One forced positive drop
makes the required budget exceed the mass saved when the original
total is greater than `bound`. -/
theorem no_tailBudgetCertificate_of_small_light_rows {n bound : Nat} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (minimum : ℝ≥0)
    (noClip : totalEdgeWeight G (fun e => min 1 (w e)) = totalEdgeWeight G w)
    (aboveBound : (bound : ℝ≥0) < totalEdgeWeight G w)
    (lightCount : ∀ u : Fin n,
      (Finset.univ.filter fun v : Fin n =>
        let actual := actualEdgeWeight G (fun e => min 1 (w e)) (u,v)
        0 < actual ∧ actual ≤ 1/4).card ≤ bound)
    (forced : ∃ e,
      0 < actualEdgeWeight G (fun e => min 1 (w e)) e ∧
      actualEdgeWeight G (fun e => min 1 (w e)) e ≤ minimum) :
    ¬ ∃ cutoff, TailBudgetCertificate G w minimum cutoff := by
  rintro ⟨cutoff, floor, bounded, budget⟩
  let capped e := min 1 (w e)
  let loss := tailLightLoss G capped cutoff
  let W := totalEdgeWeight G w
  let dropped := tailLightWeight G capped cutoff
  have row_le (u : Fin n) : outgoingLightMax G capped (cutoff u) u ≤ loss :=
    Finset.single_le_sum (f := fun u => outgoingLightMax G capped (cutoff u) u)
      (fun _ _ => bot_le) (Finset.mem_univ u)
  have dropped_le (u v : Fin n) : dropped (u,v) ≤ outgoingLightMax G capped (cutoff u) u :=
    Finset.le_sup (f := fun v => lightWeight G capped (cutoff u) (u,v)) (Finset.mem_univ v)
  have positive : 0 < loss := by
    obtain ⟨⟨u,v⟩,pos,belowFloor⟩ := forced
    have isDropped : dropped (u,v) = actualEdgeWeight G capped (u,v) := by
      have small : actualEdgeWeight G capped (u,v) ≤ cutoff u := belowFloor.trans (floor u)
      simp [dropped, tailLightWeight, lightWeight, small]
    exact (isDropped ▸ pos).trans_le ((dropped_le u v).trans (row_le u))
  have rowMass (u : Fin n) : (∑ v, dropped (u,v)) ≤ (bound : ℝ≥0) * outgoingLightMax G capped (cutoff u) u := by
    let active := Finset.univ.filter fun v => 0 < dropped (u,v)
    have count : active.card ≤ bound := by
      refine (Finset.card_le_card (t := Finset.univ.filter fun v =>
        let actual := actualEdgeWeight G capped (u,v)
        0 < actual ∧ actual ≤ 1/4) ?_).trans (lightCount u)
      intro v inActive
      have pos : 0 < dropped (u,v) := (Finset.mem_filter.mp inActive).2
      have below : actualEdgeWeight G capped (u,v) ≤ cutoff u := by
        by_contra above
        simp [dropped, tailLightWeight, lightWeight, above] at pos
      have same : dropped (u,v) = actualEdgeWeight G capped (u,v) := by
        simp [dropped, tailLightWeight, lightWeight, below]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      exact ⟨same ▸ pos, same ▸ ((dropped_le u v).trans ((row_le u).trans bounded))⟩
    have sum_eq : (∑ v ∈ active, dropped (u,v)) = ∑ v, dropped (u,v) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ outside
      refine le_antisymm (le_of_not_gt ?_) bot_le
      exact fun hp => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
    rw [← sum_eq]
    calc
      _ ≤ ∑ _v ∈ active, outgoingLightMax G capped (cutoff u) u :=
        Finset.sum_le_sum fun v _ => dropped_le u v
      _ = (active.card : ℝ≥0) * outgoingLightMax G capped (cutoff u) u := by
        simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) zero_le
  have droppedMass : (∑ e, dropped e) ≤ (bound : ℝ≥0) * loss := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ u, (bound : ℝ≥0) * outgoingLightMax G capped (cutoff u) u :=
        Finset.sum_le_sum fun u _ => rowMass u
      _ = _ := (Finset.mul_sum ..).symm
  have loss_le_one : loss ≤ 1 := bounded.trans
    (div_le_self zero_le (by exact_mod_cast (show (1 : Nat) ≤ 4 by decide)))
  have tooSmall : (1-loss)*W + (∑ e, dropped e) < W := by
    calc
      _ ≤ (1-loss)*W + (bound : ℝ≥0)*loss := add_le_add_right droppedMass _
      _ < (1-loss)*W + W*loss := add_lt_add_right (mul_lt_mul_of_pos_right aboveBound positive) _
      _ = W := by rw [mul_comm W loss, ← add_mul, tsub_add_cancel_of_le loss_le_one, one_mul]
  have budget' : totalEdgeWeight G capped ≤ (1-loss)*W + ∑ e, dropped e := budget
  have ret : W ≤ (1-loss)*W + ∑ e, dropped e := by
    change totalEdgeWeight G w ≤ (1-loss)*W + ∑ e, dropped e
    rw [← noClip]
    exact budget'
  exact (not_lt_of_ge ret) tooSmall

def originalLightCutoff (n factor : ℕ) : ℝ≥0 := (4*(factor : ℝ≥0)*(n : ℝ≥0))⁻¹

theorem originalLightCutoff_bounds {n k factor : ℕ} (nk : n≤k) (hk : 0<k) (positive : 0<factor) :
    let d := originalLightCutoff k factor
    (factor : ℝ)*((k : ℝ)*(d : ℝ))=1/4 ∧ (n : ℝ)*(d : ℝ)≤1/4 := by
  let d := originalLightCutoff k factor
  have kpos : (0 : ℝ)<k := by exact_mod_cast hk
  have alpha_ge : (1 : ℝ)≤factor := by exact_mod_cast positive
  have displayed : (d : ℝ)=(4*(factor : ℝ)*(k : ℝ))⁻¹ := by simp [d,originalLightCutoff]
  have eq : (factor : ℝ)*((k : ℝ)*(d : ℝ))=1/4 := by
    rw [displayed]
    have apos : (0 : ℝ)<factor := zero_lt_one.trans_le alpha_ge
    field_simp
  refine ⟨eq,?_⟩
  calc
    _≤(k : ℝ)*(d : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast nk) d.coe_nonneg
    _=1*((k : ℝ)*(d : ℝ)) := (one_mul _).symm
    _≤(factor : ℝ)*((k : ℝ)*(d : ℝ)) := mul_le_mul_of_nonneg_right alpha_ge (mul_nonneg kpos.le d.coe_nonneg)
    _=_ := eq

set_option maxHeartbeats 1600000 in
/-- Removing arcs preserves the original threshold demands after rescaling if
the loss is bounded on every simple path for those demands. The budget
condition pays for the rescaling from the original total weight. -/
theorem edge_uniform_of_path_light_budget_at_scale {n k : ℕ} (hn : 0<n) (nk : n≤k) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (positive : 0 < efg n (totalEdgeWeight G w))
    (cutoff : Fin n → ℝ≥0)
    (floor : ∀ u, originalLightCutoff k (efg n (totalEdgeWeight G w)) ≤ cutoff u)
    (loss : ℝ≥0) (boundedLoss : loss ≤ 1/4)
    (pathLoss : ∀ s t, (s,t) ∈ edgeThresholdDemands G w → ∀ p : SimplePath G s t,
      p.edgeWeight (tailLightWeight G (fun e => min 1 (w e)) cutoff) ≤ loss)
    (budget :
      let capped e := min 1 (w e)
      totalEdgeWeight G capped ≤ (1-loss)*totalEdgeWeight G w+
        ∑ e, tailLightWeight G capped cutoff e) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  classical
  let W := totalEdgeWeight G w
  let factor := efg n W
  let α : ℝ := factor
  let capped (e : Fin n × Fin n) := min 1 (w e)
  let minimum := originalLightCutoff k factor
  let scale : ℝ≥0 := 1-loss
  let actual := actualEdgeWeight G capped
  let kept (e : Fin n × Fin n) := if actual e ≤ cutoff e.1 then 0 else actual e
  let adjusted (e : Fin n × Fin n) := min 1 (kept e/scale)
  have alpha : (1 : ℝ)≤α := by
    change (1 : ℝ)≤(factor : ℝ)
    exact_mod_cast positive
  have apos := zero_lt_one.trans_le alpha
  have hk : 0<k := hn.trans_le nk
  have n1 : (1 : ℝ)≤n := by exact_mod_cast hn
  have cutoff_real : (minimum : ℝ)=(4*α*(k : ℝ))⁻¹ := by simp [minimum,originalLightCutoff,α]
  have mul_cutoff : (n : ℝ)*(minimum : ℝ)≤1/4 :=
    (originalLightCutoff_bounds nk hk positive).2
  have loss_le : (loss : ℝ) ≤ 1/4 := by exact_mod_cast boundedLoss
  have cutoff_lt : minimum<1 := by
    apply NNReal.coe_lt_coe.mp
    change (minimum : ℝ) < 1
    have wide := mul_le_mul_of_nonneg_right n1 minimum.coe_nonneg
    nlinarith
  have scale_real : (scale : ℝ)=1-(loss : ℝ) := by
    apply NNReal.coe_sub
    apply NNReal.coe_le_coe.mp
    norm_num
    linarith
  have scale_pos : 0<scale := NNReal.coe_pos.mp (by rw [scale_real]; linarith)
  have scale_lower : (1/2 : ℝ) ≤ scale := by rw [scale_real]; linarith
  have scale_le : scale≤1 := tsub_le_self
  have split (e : Fin n × Fin n) : kept e+tailLightWeight G capped cutoff e=actual e := by
    by_cases light : actual e≤cutoff e.1 <;> simp [kept,tailLightWeight,lightWeight,actual,light]
  have mass_split : (∑ e, kept e)+(∑ e, tailLightWeight G capped cutoff e)=totalEdgeWeight G capped := by
    rw [← Finset.sum_add_distrib,Finset.sum_congr rfl (fun e _ => split e)]
    exact_mod_cast sum_actualEdgeWeight G capped
  have stored : (∑ e, kept e) ≤ W*scale := by
    have within := mass_split.trans_le budget
    change (∑ e, kept e)+(∑ e, tailLightWeight G capped cutoff e) ≤
      scale*W+(∑ e, tailLightWeight G capped cutoff e) at within
    exact (le_of_add_le_add_right within).trans_eq (mul_comm scale W)
  have mass : totalEdgeWeight G adjusted≤W := by
    calc
      _≤∑ e, adjusted e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _≤∑ e, kept e/scale := Finset.sum_le_sum fun _ _ => min_le_right ..
      _=(∑ e, kept e)/scale := (Finset.sum_div ..).symm
      _≤W := (div_le_iff₀ scale_pos).mpr stored
  have weight_bound (e : Fin n × Fin n) : adjusted e≤2*w e := by
    have keep_le : kept e≤w e := by
      have within : actual e≤w e := by unfold actual actualEdgeWeight capped; split <;> simp
      unfold kept
      split
      · exact bot_le
      · exact within
    refine (min_le_right ..).trans ((div_le_iff₀ scale_pos).mpr (keep_le.trans ?_))
    apply NNReal.coe_le_coe.mp
    push_cast
    nlinarith [(w e).coe_nonneg]
  have thresholds : edgeThresholdDemands G w ⊆ edgeThresholdDemands G adjusted := by
    rintro ⟨s,t⟩ connected
    apply (coe_le_edgeDistance_iff G adjusted s t 1).mpr
    intro p
    apply one_le_clamped_path
    have order : 1≤p.edgeWeight capped :=
      one_le_clamped_path p w ((coe_le_edgeDistance_iff G w s t 1).mp connected p)
    have separated : p.edgeWeight capped=p.edgeWeight kept+p.edgeWeight (tailLightWeight G capped cutoff) := by
      unfold SimplePath.edgeWeight
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e member
      rw [split]
      exact (actualEdgeWeight_of_adj G capped (p.edge_adj member)).symm
    have left := pathLoss s t connected p
    have enough : scale≤p.edgeWeight kept := by
      apply tsub_le_iff_right.mpr
      exact order.trans (separated.trans_le (add_le_add_right left _))
    have scaled : p.edgeWeight (fun e => kept e/scale)=p.edgeWeight kept/scale := (Finset.sum_div ..).symm
    rw [scaled]
    exact (le_div_iff₀ scale_pos).mpr (by simpa using enough)
  have no_light : smallEdgeMass G adjusted (minimum : ℝ)=0 := by
    unfold smallEdgeMass
    apply Finset.sum_eq_zero
    intro e member
    by_cases edge : G.Adj e.1 e.2
    · have displayed := (Finset.mem_filter.mp member).2
      rw [actualEdgeWeight_of_adj G adjusted edge] at displayed ⊢
      by_cases light : actual e≤cutoff e.1
      · simp [adjusted,kept,light]
      · have retained : actual e≤kept e/scale := (le_div_iff₀ scale_pos).mpr
          (by simpa [kept,light] using mul_le_mul_of_nonneg_left scale_le (show 0≤actual e from zero_le))
        exact (not_lt_of_ge (NNReal.coe_le_coe.mp displayed)
          (lt_min cutoff_lt (((floor e.1).trans_lt (lt_of_not_ge light)).trans_le retained))).elim
    · simp [actualEdgeWeight_of_not_adj G adjusted edge]
  have oracle : HasEdgeRoundingFactor G adjusted α := efg_round_atMost hn G adjusted mass
  have small : α*smallEdgeMass G adjusted (4*α*(k : ℝ))⁻¹≤1/4 := by
    rw [← cutoff_real,no_light]
    norm_num
  obtain ⟨X,valid,probability⟩ := edge_family_of_small_mass G adjusted α k (Fintype.card_fin n) hn hk apos oracle small
  refine ⟨smallMassHorizon n k (totalEdgeWeight G adjusted) α,smallMassHorizon_mono hn apos.le mass,
    Nat.zero_lt_succ _,X,?_,?_⟩
  · intro i
    exact ⟨(valid i).1,fun s t d => (valid i).2 s t (thresholds d)⟩
  · intro e
    have compare := NNReal.coe_le_coe.mpr (weight_bound e)
    push_cast at compare
    calc
      _ ≤ 8*α*(adjusted e : ℝ) := probability e
      _ ≤ 8*α*(2*(w e : ℝ)) := mul_le_mul_of_nonneg_left compare (by positivity)
      _ = _ := by ring

/-- A near-linear family at the exact original gap using per-tail removal thresholds. The common floor bounds the horizon, and the sum of removed row maxima bounds the path loss. -/
theorem edge_uniform_of_tail_light_budget_at_scale {n k : ℕ} (hn : 0<n) (nk : n≤k) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (positive : 0 < efg n (totalEdgeWeight G w))
    (cutoff : Fin n → ℝ≥0)
    (floor : ∀ u, originalLightCutoff k (efg n (totalEdgeWeight G w)) ≤ cutoff u)
    (boundedLoss : tailLightLoss G (fun e => min 1 (w e)) cutoff ≤ 1/4)
    (budget :
      let capped e := min 1 (w e)
      totalEdgeWeight G capped ≤ (1-tailLightLoss G capped cutoff)*totalEdgeWeight G w+
        ∑ e, tailLightWeight G capped cutoff e) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  exact edge_uniform_of_path_light_budget_at_scale hn nk G w positive cutoff floor
    (tailLightLoss G (fun e => min 1 (w e)) cutoff) boundedLoss
    (fun _ _ _ p => edge_path_tail_light_loss_le p (fun e => min 1 (w e)) cutoff) budget

/-- A feasible profile in the finite threshold sets suffices for the
original-budget short family. -/
theorem edge_uniform_of_finite_tail_budget_at_scale {n k : Nat} (hn : 0<n) (nk : n≤k)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (positive : 0 < efg n (totalEdgeWeight G w))
    (feasible :
      let d := originalLightCutoff k (efg n (totalEdgeWeight G w))
      ∃ cutoff, (∀ u, cutoff u ∈ tailCutoffCandidates G (fun e => min 1 (w e)) d u) ∧
        TailBudgetCertificate G w d cutoff) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  obtain ⟨cutoff, _, floor, loss, budget⟩ := feasible
  exact edge_uniform_of_tail_light_budget_at_scale hn nk G w positive cutoff floor loss budget

set_option maxHeartbeats 1600000 in
/-- A near-linear family at the exact original gap when the removed mass
and clipping savings cover the rescaling. -/
theorem edge_uniform_of_outgoing_light_budget_at_scale {n k : ℕ} (hn : 0<n) (nk : n≤k) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (positive : 0 < efg n (totalEdgeWeight G w))
    (budget :
      let capped e := min 1 (w e)
      let cutoff := originalLightCutoff k (efg n (totalEdgeWeight G w))
      totalEdgeWeight G capped ≤ (1-outgoingLightLoss G capped cutoff)*totalEdgeWeight G w+
        ∑ e, lightWeight G capped cutoff e) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n k W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) := by
  let capped (e : Fin n × Fin n) := min 1 (w e)
  let d := originalLightCutoff k (efg n (totalEdgeWeight G w))
  have maxLoss : outgoingLightLoss G capped d ≤ 1/4 := by
    refine (outgoing_light_loss_le G capped d).trans ?_
    exact_mod_cast (originalLightCutoff_bounds nk (hn.trans_le nk) positive).2
  exact edge_uniform_of_tail_light_budget_at_scale hn nk G w positive
    (fun _ => d) (fun _ => le_rfl) maxLoss budget

theorem edge_uniform_of_outgoing_light_budget {n : ℕ} (hn : 0<n) (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (positive : 0 < efg n (totalEdgeWeight G w))
    (budget :
      let capped e := min 1 (w e)
      let cutoff := originalLightCutoff n (efg n (totalEdgeWeight G w))
      totalEdgeWeight G capped ≤ (1-outgoingLightLoss G capped cutoff)*totalEdgeWeight G w+
        ∑ e, lightWeight G capped cutoff e) :
    let W := totalEdgeWeight G w
    let α : ℝ := efg n W
    ∃ T ≤ smallMassHorizon n n W α, 0<T ∧
      ∃ X : Fin T → Finset (Fin n × Fin n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤ 16*α*(w e : ℝ) :=
  edge_uniform_of_outgoing_light_budget_at_scale hn le_rfl G w positive budget

end

end DirectedFlowCutGap.ExactFlowCutGap
