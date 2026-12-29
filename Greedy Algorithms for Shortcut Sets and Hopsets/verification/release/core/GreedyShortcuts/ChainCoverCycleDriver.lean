import GreedyShortcuts.ChainCoverCycleSolver
import GreedyShortcuts.ChainCoverGreedyInput
import GreedyShortcuts.RawReferenceShortcuts

/-! Supply the native split-flow cycle solver to the same checked
extractor and both existing greedy objectives. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DirectedPaths CanonicalSegments PriceInput

/-- Raw edge records to checked original-label chains, using native
cycle cancellation for the amounts and the certificate prices. -/
def cycleCover (records : List (ℕ × ℕ)) (total ell : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total) : Option {out : DecodedCover // out.Realizes records total ell} :=
  match hp : prepare records with
  | none => none
  | some p =>
    (solveSplitByCycles (min ell p.labels.size) p.edges).bind fun result =>
      match hc : coverFromCertificate p ell result.prices result.amounts with
      | none => none
      | some out => some ⟨out,coverFromCertificate_realizes records total ell hp bound he hle hc⟩

theorem cycleCover_complete (records : List (ℕ × ℕ)) (total ell : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) :
    (cycleCover records total ell bound he hle).isSome = true := by
  unfold cycleCover
  split
  · rename_i hz
    obtain ⟨p,hp⟩ := prepare_complete records total bound
      (fun s q hq => hG s q ((original_walk_iff records q).mpr hq))
    rw [hp] at hz
    contradiction
  · rename_i p hp
    have hm := prepare_sound hp
    obtain ⟨result,hs,hok⟩ := solveSplitByCycles_spec (Prepared.acyclic hm)
      (min ell p.labels.size) p.edges hm.nodup
      (fun u v => ⟨fun h => ⟨ne_of_lt (hm.forward u v h),h⟩,And.right⟩)
    rw [hs,Option.bind_some]
    split
    · rename_i hz
      obtain ⟨out,hout,_⟩ := coverFromCertificate_spec records total ell hp bound he hle
        result.prices result.amounts (fun _ => hok)
      rw [hout] at hz
      contradiction
    · rfl

/-- Preserve the printed normalized objective after the native cover. -/
def cycleOriginalRun (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) :
    Option (Finset (Fin total × Fin total)) :=
  (cycleCover records total ell bound he hle).map fun out =>
    DecodedCover.originalShortcuts out.property hG D

/-- Use the separate corrected fixed-reference objective. -/
def cycleReferenceRun (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) :
    Option (Finset (Fin total × Fin total)) :=
  (cycleCover records total ell bound he hle).map fun out =>
    DecodedCover.referenceShortcuts out.property hG D

theorem cycleOriginalRun_verified (records : List (ℕ × ℕ)) (total ell D R : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records)))
    (hD : 3 ≤ D) (hR : 0 < R) (hscale : R^3 ≤ D^2) :
    let G := edgeGraph (originalEdges total records)
    ∃ H, cycleOriginalRun records total ell D bound he hle hG = some H ∧
      H ⊆ candidates G ∧
      H.card ≤ (6*PathFour.computedHeight total+1)*total + 2*(256*(total*ell)/R^2+1) ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 2*(total/ell)+5*D+4 := by
  obtain ⟨out,ho⟩ := Option.isSome_iff_exists.mp (cycleCover_complete records total ell bound he hle hG)
  obtain ⟨hlegal,hr,hh⟩ := DecodedCover.originalShortcuts_spec out.property hG D (by omega)
  exact ⟨_,by simp only [cycleOriginalRun,ho,Option.map_some],hlegal,
    DecodedCover.originalShortcuts_card_moment out.property hG D R hD hR hscale,hr,hh⟩

theorem cycleReferenceRun_verified (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) (hD : 4 ≤ D) :
    let G := edgeGraph (originalEdges total records)
    ∃ H, cycleReferenceRun records total ell D bound he hle hG = some H ∧
      H ⊆ candidates G ∧
      H.card ≤ (6*PathFour.computedHeight total+1)*total + 2*(128*(total*ell)/D^2+1) ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 2*(total/ell)+5*D+4 := by
  obtain ⟨out,ho⟩ := Option.isSome_iff_exists.mp (cycleCover_complete records total ell bound he hle hG)
  obtain ⟨hlegal,hsize,hr,hh⟩ := DecodedCover.referenceShortcuts_spec out.property hG D hD
  exact ⟨_,by simp only [cycleReferenceRun,ho,Option.map_some],hlegal,hsize,hr,hh⟩

/-- Rounded paper-style cover capacity for the corrected cube-root target. -/
def referenceCoverWidth (total : ℕ) : ℕ :=
  min total (2 * RawReferenceShortcuts.radius total ^ 2)

/-- Raw-record corrected Algorithm 2 with a flow-produced chain cover. -/
def defaultCycleReferenceRun (records : List (ℕ × ℕ)) (total : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (acyclic : Acyclic (edgeGraph (originalEdges total records))) :
    Option (Finset (Fin total × Fin total)) :=
  if hzero : total = 0 then some ∅
  else
    cycleReferenceRun records total (referenceCoverWidth total)
      (RawReferenceShortcuts.radius total) bound
      (by
        have hr := UniformChainPacking.referenceRadius_spec total
        rw [← RawReferenceShortcuts.radius_eq] at hr
        exact lt_min (Nat.pos_of_ne_zero hzero)
          (Nat.mul_pos (by decide) (pow_pos (by have := hr.1; omega) _)))
      (min_le_left _ _) acyclic

/-- The corrected raw run succeeds on every legal DAG input, with actual
shortcut size, hopbound, and exact reachability preservation. -/
theorem defaultCycleReferenceRun_verified (records : List (ℕ × ℕ)) (total : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (acyclic : Acyclic (edgeGraph (originalEdges total records))) :
    let G := edgeGraph (originalEdges total records)
    let D := RawReferenceShortcuts.radius total
    ∃ H, defaultCycleReferenceRun records total bound acyclic = some H ∧
      H ⊆ candidates G ∧ H.card ≤ (6 * PathFour.height total + 513) * total + 2 ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 7 * D + 4 := by
  by_cases hzero : total = 0
  · subst total
    refine ⟨∅, by simp [defaultCycleReferenceRun], Finset.empty_subset _, by simp, ?_, ?_⟩
    · intro s
      exact Fin.elim0 s
    · intro s
      exact Fin.elim0 s
  let D := RawReferenceShortcuts.radius total
  let ell := referenceCoverWidth total
  have hscale : 4 ≤ D ∧ total ≤ D ^ 3 := by
    dsimp [D]
    rw [RawReferenceShortcuts.radius_eq]
    exact UniformChainPacking.referenceRadius_spec total
  have hwidth : ell ≤ 2 * D ^ 2 := min_le_right _ _
  have hpos : 0 < ell := lt_min (Nat.pos_of_ne_zero hzero)
    (Nat.mul_pos (by decide) (pow_pos (by have := hscale.1; omega) _))
  have hcover : total / ell ≤ D := by
    change total / min total (2 * D ^ 2) ≤ D
    by_cases hsmall : total ≤ 2 * D ^ 2
    · rw [min_eq_left hsmall, Nat.div_self (Nat.pos_of_ne_zero hzero)]
      omega
    · rw [min_eq_right (by omega)]
      exact Nat.div_le_of_le_mul (hscale.2.trans (by nlinarith))
  obtain ⟨H, houtput, hlegal, hsize, hreach, hhops⟩ :=
    cycleReferenceRun_verified records total ell D bound hpos (min_le_left _ _)
      acyclic hscale.1
  have hgreedy : 128 * (total * ell) / D ^ 2 ≤ 256 * total := by
    refine Nat.div_le_of_le_mul ((Nat.mul_le_mul_left 128
      (Nat.mul_le_mul_left total hwidth)).trans ?_)
    exact le_of_eq (by ring)
  rw [PathFour.computedHeight_eq] at hsize
  refine ⟨H, ?_, hlegal, ?_, hreach, ?_⟩
  · simpa only [defaultCycleReferenceRun, dite_eq_right hzero] using houtput
  · nlinarith
  · intro s t hst
    have hh := hhops s t hst
    change hopDist (augment (edgeGraph (originalEdges total records)) H) s t ≤ 7 * D + 4
    omega

end GreedyShortcuts.ChainCoverFlow.SparseInput
