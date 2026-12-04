import OnlineReachabilityPreservers.CycleTailPhaseSubdivision
import OnlineReachabilityPreservers.CycleTailRowPhaseTransport

/-! Sparse phases for a cycle of length seven plus a multiple of three,
with a pendant path on a positive multiple of three further vertices. -/
set_option autoImplicit false

namespace OnlineReachabilityPreservers.SourceAudit

open Finset SimpleGraph
open scoped Classical

private abbrev lastLabel (a b : ℕ) : ℕ := 9+3*(a+b)

/-- The attachment follows the cycle vertices and precedes the tail vertices. -/
def cycleTailPhaseAttachment (a b : ℕ) : Fin (lastLabel a b+1) :=
  ⟨6+3*a, by dsimp only [lastLabel]; omega⟩

private abbrev nextTail (a b : ℕ) : Fin (lastLabel a b+1) :=
  ⟨7+3*a, by dsimp only [lastLabel]; omega⟩

private abbrev cycleRight (a b : ℕ) : Fin (lastLabel a b+1) :=
  ⟨1, by dsimp only [lastLabel]; omega⟩

private theorem attachmentPositive (a b : ℕ) : 0 < (cycleTailPhaseAttachment a b).val := by
  simp [cycleTailPhaseAttachment]

private def HasCycleTailPhases (a b : ℕ) : Prop :=
  ∃ phases : SevenSparsePhases (cycleTailGraph (cycleTailPhaseAttachment a b) (attachmentPositive a b)),
    SevenPhasesBalanced phases.mask 0 (cycleRight a b) ∧
    SevenPhasesBalanced phases.mask (cycleTailPhaseAttachment a b) (nextTail a b)

private theorem basePhases : HasCycleTailPhases 0 0 := by
  let base : SevenSparsePhases sevenCycleThreePath := {
    mask := sevenCycleThreePathMask
    safe := sevenCycleThreePathMask_safe
    edgeBound := by
      intro x y adj
      convert sevenCycleThreePathMask_edge_bound x y adj using 2
      apply congrArg Finset.card
      ext a
      simp
    mass := by simp [sevenCycleThreePathMask_card] }
  have correspond (x y : Fin 10) :
      sevenCycleThreePath.Adj x y ↔
        (cycleTailGraph (cycleTailPhaseAttachment 0 0) (attachmentPositive 0 0)).Adj x y := by
    simp only [sevenCycleThreePath, cycleTailGraph, Fin.ext_iff, cycleTailPhaseAttachment,
      Fin.val_zero]
  have balance {x y : Fin 10} (edge : (x = 0 ∧ y = 1) ∨ (x = 6 ∧ y = 7)) :
      SevenPhasesBalanced base.mask x y := by
    obtain ⟨covered, left, right, both⟩ := sevenCycleThreePathMask_balanced_edges x y edge
    refine ⟨covered, ?_⟩
    intro state
    fin_cases state
    · have bound : 7 * ((univ : Finset (Fin 7)).filter
          (fun a => x ∈ sevenCycleThreePathMask a ∧ y ∉ sevenCycleThreePathMask a)).card ≤ 3*7 := by omega
      convert bound using 2
      apply congrArg Finset.card
      ext a
      simp [base, retainedEdgePattern]
    · have bound : 7 * ((univ : Finset (Fin 7)).filter
          (fun a => x ∉ sevenCycleThreePathMask a ∧ y ∈ sevenCycleThreePathMask a)).card ≤ 3*7 := by omega
      convert bound using 2
      apply congrArg Finset.card
      ext a
      simp [base, retainedEdgePattern]
    · have bound : 7 * ((univ : Finset (Fin 7)).filter
          (fun a => x ∈ sevenCycleThreePathMask a ∧ y ∈ sevenCycleThreePathMask a)).card ≤ 3*7 := by omega
      convert bound using 2
      apply congrArg Finset.card
      ext a
      simp [base, retainedEdgePattern]
  exact ⟨base.map (Equiv.refl _) correspond,
    base.map_balanced (Equiv.refl _) correspond (balance (Or.inl ⟨rfl, rfl⟩)),
    base.map_balanced (Equiv.refl _) correspond (balance (Or.inr ⟨rfl, rfl⟩))⟩

private theorem growCycle (a : ℕ) (old : HasCycleTailPhases a 0) :
    HasCycleTailPhases (a+1) 0 := by
  obtain ⟨phase, cycleBalanced, tailBalanced⟩ := old
  let e : Fin (lastLabel a 0) := 0
  let c := cycleTailPhaseAttachment a 0
  have realCycle : 2 ≤ c.val := by change 2 ≤ 6+3*a; omega
  have oldLeft : e.castSucc = 0 := rfl
  have oldRight : e.succ = cycleRight a 0 := rfl
  have valid : SevenPhasesBalanced phase.mask e.castSucc e.succ := by
    rw [oldLeft, oldRight]
    exact cycleBalanced
  let labels := insertThreeAfter e
  let kept := cycleTailSubdividedPhases e c realCycle phase valid
  have first := cycleTailSubdividedPhases_first_balanced e c realCycle phase valid
  have tail := cycleTailSubdividedPhases_old_balanced e c realCycle phase valid tailBalanced
  have att : labels (.inl c) = cycleTailPhaseAttachment (a+1) 0 := by
    apply Fin.ext
    change (insertThreeAfter e (.inl c)).val = 6+3*(a+1)
    rw [insertThreeAfter_old_val]
    change (if 6+3*a ≤ 0 then 6+3*a else 6+3*a+3) = 6+3*(a+1)
    split <;> omega
  have next : labels (.inl (nextTail a 0)) = nextTail (a+1) 0 := by
    apply Fin.ext
    change (insertThreeAfter e (.inl (nextTail a 0))).val = 7+3*(a+1)
    rw [insertThreeAfter_old_val]
    change (if 7+3*a ≤ 0 then 7+3*a else 7+3*a+3) = 7+3*(a+1)
    split <;> omega
  have left : labels (.inl e.castSucc) = 0 := by
    apply Fin.ext
    rw [show labels (.inl e.castSucc) = insertThreeAfter e (.inl e.castSucc) from rfl,
      insertThreeAfter_old_val]
    rfl
  have right : labels (.inr 0) = cycleRight (a+1) 0 := rfl
  have transfer (x y : Fin (lastLabel (a+1) 0+1)) :
      (cycleTailGraph (labels (.inl c)) (by rw [att]; exact attachmentPositive _ _)).Adj x y ↔
      (cycleTailGraph (cycleTailPhaseAttachment (a+1) 0) (attachmentPositive _ _)).Adj x y := by
    simp only [cycleTailGraph, att]
  have cycleBound : SevenPhasesBalanced kept.mask 0 (cycleRight (a+1) 0) := by
    rwa [← left, ← right]
  have tailBound : SevenPhasesBalanced kept.mask (labels (.inl c)) (nextTail (a+1) 0) := by
    rwa [← next]
  refine ⟨kept.map (Equiv.refl _) transfer, kept.map_balanced (Equiv.refl _) transfer cycleBound, ?_⟩
  simpa only [Equiv.refl_apply, att] using kept.map_balanced (Equiv.refl _) transfer tailBound

private theorem growTail (a b : ℕ) (old : HasCycleTailPhases a b) :
    HasCycleTailPhases a (b+1) := by
  obtain ⟨phase, cycleBalanced, tailBalanced⟩ := old
  let e : Fin (lastLabel a b) := ⟨6+3*a, by dsimp only [lastLabel]; omega⟩
  let c := cycleTailPhaseAttachment a b
  have realCycle : 2 ≤ c.val := by change 2 ≤ 6+3*a; omega
  have oldLeft : e.castSucc = c := rfl
  have oldRight : e.succ = nextTail a b := by
    apply Fin.ext
    change 6+3*a+1 = 7+3*a
    omega
  have valid : SevenPhasesBalanced phase.mask e.castSucc e.succ := by
    rw [oldLeft, oldRight]
    exact tailBalanced
  let labels := insertThreeAfter e
  let kept := cycleTailSubdividedPhases e c realCycle phase valid
  have first := cycleTailSubdividedPhases_first_balanced e c realCycle phase valid
  have cycle := cycleTailSubdividedPhases_old_balanced e c realCycle phase valid cycleBalanced
  have att : labels (.inl c) = cycleTailPhaseAttachment a (b+1) := by
    apply Fin.ext
    change (insertThreeAfter e (.inl c)).val = 6+3*a
    rw [insertThreeAfter_old_val]
    exact ite_eq_left (show 6+3*a ≤ 6+3*a from le_rfl)
  have next : labels (.inr 0) = nextTail a (b+1) := by
    apply Fin.ext
    change (insertThreeAfter e (.inr 0)).val = 7+3*a
    rw [insertThreeAfter_new_val]
    change (6+3*a)+1+0 = 7+3*a
    omega
  have zero : labels (.inl 0) = 0 := by
    apply Fin.ext
    change (insertThreeAfter e (.inl 0)).val = 0
    rw [insertThreeAfter_old_val]
    exact ite_eq_left (Nat.zero_le _)
  have one : labels (.inl (cycleRight a b)) = cycleRight a (b+1) := by
    apply Fin.ext
    change (insertThreeAfter e (.inl (cycleRight a b))).val = 1
    rw [insertThreeAfter_old_val]
    change (if 1 ≤ 6+3*a then 1 else 4) = 1
    exact ite_eq_left (by omega)
  have transfer (x y : Fin (lastLabel a (b+1)+1)) :
      (cycleTailGraph (labels (.inl c)) (by rw [att]; exact attachmentPositive _ _)).Adj x y ↔
      (cycleTailGraph (cycleTailPhaseAttachment a (b+1)) (attachmentPositive _ _)).Adj x y := by
    simp only [cycleTailGraph, att]
  have cycleBound : SevenPhasesBalanced kept.mask 0 (cycleRight a (b+1)) := by
    rwa [← zero, ← one]
  have tailBound : SevenPhasesBalanced kept.mask (labels (.inl c)) (nextTail a (b+1)) := by
    rw [← next]
    exact first
  refine ⟨kept.map (Equiv.refl _) transfer, kept.map_balanced (Equiv.refl _) transfer cycleBound, ?_⟩
  simpa only [Equiv.refl_apply, att] using kept.map_balanced (Equiv.refl _) transfer tailBound

private theorem phases (a b : ℕ) : HasCycleTailPhases a b := by
  induction b with
  | zero =>
    induction a with
    | zero => exact basePhases
    | succ a ih => exact growCycle a ih
  | succ b ih => exact growTail a b ih

/-- Every cycle in this family has seven safe phases with the three-fifths
mass and three-sevenths edge bounds. -/
theorem cycleTailGraph_seven_sparse_phases (a b : ℕ) :
    Nonempty (SevenSparsePhases (cycleTailGraph (cycleTailPhaseAttachment a b) (attachmentPositive a b))) :=
  let ⟨data, _⟩ := phases a b
  ⟨data⟩

/-- The entire unmarked ordered system admits the local phase criterion.
The ascending row has a cycle of length `7+3a` and a tail on `3+3b` vertices. -/
theorem cycleTailRows_seven_sparse_phase_shape (a b : ℕ) :
    ResidualIncidenceComponentsLocalMasksOrDegreeTwo (cycleTailRows (cycleTailPhaseAttachment a b))
      (fun _ _ => none) := by
  obtain ⟨data⟩ := cycleTailGraph_seven_sparse_phases a b
  have mass : (3*7)*(lastLabel a b+1) ≤ 5*(∑ a, (data.mask a).card) := by
    simpa only [Fintype.card_fin] using data.mass
  apply cycleTailRows_local_shape_of_phases _ (attachmentPositive a b) 7 (by decide) data.mask data.safe mass
  intro x y adj
  convert data.edgeBound adj using 2
  apply congrArg Finset.card
  ext a
  simp

/-- The phase repair retains at least three fifths of the incidences
of each ordered input, with at most one opposite partner per retained
row-label incidence. -/
theorem cycleTailRows_seven_sparse_phase_repair (a b : ℕ) :
    let rows := cycleTailRows (cycleTailPhaseAttachment a b)
    ∃ kept : Fin (lastLabel a b+2) → List (Fin (lastLabel a b+1)),
      (∀ i, (kept i).Sublist (rows i)) ∧ UniqueOppositePartnersAtVertices kept ∧
      3*(∑ i, (rows i).length) ≤ 5*(∑ i, (kept i).length) := by
  let attachment := cycleTailPhaseAttachment a b
  have positive := attachmentPositive a b
  have four : HalfBridgeFree (BeforeIn (cycleTailRows attachment)) 4 :=
    cycleTailRows_halfFree attachment positive (by change 4 ≤ 6+3*a; omega)
  have compatible : MarkedOppositeCohorts (cycleTailRows attachment) (fun _ _ => none) := by
    intro i j x y forward backward
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨kept, sub, _, unique, mass⟩ :=
    exists_local_opposite_partner_sublists_of_local_residual_masks (cycleTailRows attachment)
      (fun i => (cycleTailRows_valid attachment positive i).2) four _ compatible
      (cycleTailRows_seven_sparse_phase_shape a b)
  exact ⟨kept, sub, unique, mass⟩

end OnlineReachabilityPreservers.SourceAudit
