import GreedyShortcuts.ChainRankPopulationHalving
import GreedyShortcuts.ChainCoverCycleDriver
import GreedyShortcuts.ChainPopulationDecaySensitive

/-! Transfer the unrestricted population-halving size bound to the
executable original objective, with its actual tie rule and cover data. -/
namespace GreedyShortcuts.ChainExecutableGreedy

open DirectedPaths ChainDistance.Context FiniteExecutableGreedy

private theorem run_segment_maximizes {n m : ℕ} (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (D : ℕ) (hD : 2 ≤ D) (Q start : ℕ) (hcut : D ≤ Q) :
    let H := fun i => run (choices edge) (ChainExecutableObjective.potential T edge)
      (ChainExecutableObjective.stopped T edge D) (start+i)
    (∀ i, H i ⊆ candidates T.G) ∧ Monotone H ∧
      ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
        T.potential (H (i+1)) ≤ T.potential (insert e (H i)) := by
  let H := fun i => run (choices edge) (ChainExecutableObjective.potential T edge)
    (ChainExecutableObjective.stopped T edge D) (start+i)
  let impl := represents T edge he D hD
  have hnext (i : ℕ) : H (i+1) = step (choices edge) (ChainExecutableObjective.potential T edge)
      (ChainExecutableObjective.stopped T edge D) (H i) := rfl
  have hlegal (i : ℕ) : H i ⊆ candidates T.G := impl.run_legal (start+i)
  refine ⟨hlegal,monotone_nat_of_le_succ (fun i => ?_),?_⟩
  · change H i ⊆ H (i+1)
    rw [hnext]
    by_cases hs : T.stopped D (H i)
    · rw [impl.step_of_stopped _ (hlegal i) hs]
    · obtain ⟨e,_,hstep,_⟩ := impl.step_minimizes _ (hlegal i) hs
      rw [hstep]
      exact Finset.subset_insert _ _
  · intro i hi e he
    have hs : ¬ T.stopped D (H i) := fun h => hi (fun st hst => (h st hst).trans hcut)
    obtain ⟨f,_,hstep,hmin⟩ := impl.step_minimizes _ (hlegal i) hs
    change T.potential (H (i+1)) ≤ T.potential (insert e (H i))
    rw [hnext,hstep]
    exact hmin e he

/-- The executable original greedy stage has the unsaturated-demand
phase bound with its own list-order tie policy. -/
theorem phase_stopped_population_unsaturated {n m : ℕ} (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (D : ℕ) (hD : 2 ≤ D) (Q start : ℕ) (hcut : D ≤ Q) :
    let H := fun i => run (choices edge) (ChainExecutableObjective.potential T edge)
      (ChainExecutableObjective.stopped T edge D) (start+i)
    let U := (T.unsaturated (H 0)).card
    T.stopped Q (H (2*(rankPopulationDecayFactor m*U/Q^2+1))) := by
  obtain ⟨hl,hm,hb⟩ := run_segment_maximizes T edge he D hD Q start hcut
  simpa only [Fintype.card_fin] using
    T.trace_stopped_population_unsaturated _ Q (hD.trans hcut) hl hm hb

/-- Apply the shifted rank-population estimate directly to the same
literal raw-potential run, beginning at an arbitrary round. -/
theorem phase_stopped_latest_high_population {n m : ℕ} (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (D : ℕ) (hD : 2 ≤ D) (Q start : ℕ) (hcut : D ≤ Q) :
    let H := fun i => run (choices edge) (ChainExecutableObjective.potential T edge)
      (ChainExecutableObjective.stopped T edge D) (start+i)
    let q := max 2 (m.log2+1)
    let K := (T.latestTailChoices (H 0)).card
    let U := (T.aboveTwo (H 0)).card
    let W := Nat.nthRoot 3 (6*K*U^2)+1
    let reserve := (T.uncoveredUnsaturated (H 0)).card
    T.stopped Q (H (q^4*W/Q^2+1 + ((512*q^4*W*Q+512*q^6*reserve)/Q^3+1))) := by
  obtain ⟨hl,hm,hb⟩ := run_segment_maximizes T edge he D hD Q start hcut
  simpa only [Fintype.card_fin] using
    T.trace_stopped_latest_high_population _ Q _ (hD.trans hcut) hl hm hb
      (Nat.lt_pow_nthRoot_add_one (by decide) _).le

theorem output_card_population_halving {n m : ℕ} (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool) (he : ∀ u v, edge u v = true ↔ T.G u v)
    (D : ℕ) (hD : 2 ≤ D) :
    (output T edge D).card ≤ 2*(rankPopulationDecayFactor m*(n*m)/D^2+1) := by
  let A := T.algorithm D hD
  let impl := represents T edge he D hD
  let X (i : ℕ) : A.State := ⟨run (choices edge) (ChainExecutableObjective.potential T edge)
    (ChainExecutableObjective.stopped T edge D) i,impl.run_legal i⟩
  have hNext (i : ℕ) : T.potential (X (i+1)).1 ≤ T.potential (A.step (X i)).1 :=
    (impl.step_potential_eq (X i)).le
  have hStable (i : ℕ) (hi : T.stopped D (X i).1) : T.stopped D (X (i+1)).1 := by
    have h := impl.step_of_stopped _ (X i).2 hi
    change (X (i+1)).1 = (X i).1 at h
    exact h.symm ▸ hi
  have hBound := impl.final_card_of_stopped_at _ (T.trace_stopped_population_halving D hD X hNext hStable)
  have hCount : T.important.card ≤ n*m := by simpa using T.important_card
  refine hBound.trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hCount)) 1)

end GreedyShortcuts.ChainExecutableGreedy

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DirectedPaths CanonicalSegments ChainDistance.Context

theorem DecodedCover.originalShortcuts_card_population_halving {out : DecodedCover}
    {records : List (ℕ × ℕ)} {total ell : ℕ} (h : out.Realizes records total ell)
    (hG : Acyclic (edgeGraph (originalEdges total records))) (D : ℕ) (hD : 2 ≤ D) :
    (DecodedCover.originalShortcuts h hG D).card ≤
      (6*PathFour.computedHeight total+1)*total + 2*(rankPopulationDecayFactor ell*(total*ell)/D^2+1) := by
  let T := DecodedCover.context h hG
  let edge := rawEdge records total
  have he : ∀ u v, edge u v = true ↔ T.G u v := rawEdge_iff records total
  have hbase : T.base.card ≤ (6*PathFour.computedHeight total+1)*total := by
    change T.base.card ≤ T.K*total
    simpa only [ChainDistance.Context.base,Fintype.card_fin] using
      (ChainNormalization.union_card_le T.chains T.disjoint T.witnesses)
  have hGreedy := ChainExecutableGreedy.output_card_population_halving T edge he D hD
  have hCoeff := Nat.mul_le_mul (rankPopulationDecayFactor_mono h.1) (Nat.mul_le_mul_left total h.1)
  have hLe := Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.div_le_div_right (c := D^2) hCoeff) 1)
  exact (Finset.card_union_le T.base (ChainExecutableGreedy.output T edge D)).trans
    (Nat.add_le_add hbase (hGreedy.trans hLe))

theorem originalRun_card_population_halving (solve : {n : ℕ} → PriceInput.Request n → Option (List ℕ))
    (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : Acyclic (edgeGraph (originalEdges total records))) (hD : 2 ≤ D)
    {H : Finset (Fin total × Fin total)} (ho : originalRun solve records total ell D bound he hle hG = some H) :
    H.card ≤ (6*PathFour.computedHeight total+1)*total + 2*(rankPopulationDecayFactor ell*(total*ell)/D^2+1) := by
  obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp ho
  exact DecodedCover.originalShortcuts_card_population_halving out.property hG D hD

/-- The integer floors of the paper's scales. This avoids a divisibility
or exact-cube assumption on the original graph size. -/
theorem population_halving_printed_scales (n : ℕ) (hn : 8 ≤ n) :
    let D := Nat.nthRoot 3 n
    let ell := Nat.nthRoot 3 (8*n^2)
    2 ≤ D ∧ 0 < ell ∧ ell ≤ n ∧ ell ≤ 5*D^2 ∧ n/ell ≤ D := by
  let D := Nat.nthRoot 3 n
  let ell := Nat.nthRoot 3 (8*n^2)
  let r := Nat.nthRoot 3 (n^2)
  have hDegree : (3 : ℕ) ≠ 0 := by decide
  have hD : 2 ≤ D := (Nat.le_nthRoot_iff hDegree).mpr hn
  have hTop : n < (D+1)^3 := Nat.lt_pow_nthRoot_add_one hDegree _
  have hSquare : 0 < n^2 := Nat.pow_pos (by omega)
  have hr : 1 ≤ r := (Nat.le_nthRoot_iff hDegree).mpr (by simpa using Nat.succ_le_of_lt hSquare)
  have hrBound : r^3 ≤ n^2 := Nat.pow_nthRoot_le (.inl hDegree)
  have hTwice : 2*r ≤ ell := (Nat.le_nthRoot_iff hDegree).mpr (by
    rw [show (2*r)^3 = 8*r^3 by ring]
    exact Nat.mul_le_mul_left _ hrBound)
  have hell : 0 < ell := by omega
  have hSize : ell^3 ≤ 8*n^2 := Nat.pow_nthRoot_le (.inl hDegree)
  have hle : ell ≤ n := (Nat.pow_le_pow_iff_left hDegree).mp (hSize.trans (by
    rw [show n^3 = n*n^2 by ring]
    exact Nat.mul_le_mul_right _ hn))
  have hWidth : ell ≤ 5*D^2 := by
    have hBound : ell ≤ 2*(D+1)^2 := (Nat.pow_le_pow_iff_left hDegree).mp (hSize.trans (by
      rw [show (2*(D+1)^2)^3 = 8*((D+1)^3)^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTop.le 2)))
    exact hBound.trans (by nlinarith [Nat.mul_le_mul_left D hD])
  refine ⟨hD,hell,hle,hWidth,?_⟩
  change n/ell ≤ D
  by_contra! hBad
  have hLower : n^2 ≤ ell^3 := (Nat.lt_pow_nthRoot_add_one hDegree (n^2)).le.trans
    (Nat.pow_le_pow_left (show r+1 ≤ ell by omega) 3)
  have hProduct := (Nat.le_div_iff_mul_le hell).mp (show D+1 ≤ n/ell by omega)
  have hCubed := Nat.pow_le_pow_left hProduct 3
  rw [mul_pow,show n^3 = n*n^2 by ring] at hCubed
  exact (Nat.not_lt_of_ge hCubed) ((Nat.mul_lt_mul_of_pos_right hTop hSquare).trans_le
    (Nat.mul_le_mul_left _ hLower))

private theorem population_card_at_scale (n ell D : ℕ) (hD : 2 ≤ D) (hWidth : ell ≤ 5*D^2) :
    (6*PathFour.computedHeight n+1)*n + 2*(rankPopulationDecayFactor ell*(n*ell)/D^2+1) ≤
      (6*PathFour.computedHeight n+1+10*rankPopulationDecayFactor ell)*n+2 := by
  let C := rankPopulationDecayFactor ell
  have hDiv := Nat.div_le_div_right (c := D^2)
    (Nat.mul_le_mul_left C (Nat.mul_le_mul_left n hWidth))
  rw [show C*(n*(5*D^2)) = (5*C*n)*D^2 by ring,
    Nat.mul_div_cancel _ (Nat.pow_pos (by omega))] at hDiv
  calc
    _ ≤ (6*PathFour.computedHeight n+1)*n + 2*(5*C*n+1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hDiv 1)) _
    _ = _ := by change _ = (6*PathFour.computedHeight n+1+10*C)*n+2; ring

/-- The existing callback-free driver, at the rounded paper scales for
`n ≥ 8`, has the unrestricted polylogarithmic size bound. -/
theorem cycleOriginalRun_population_halving (records : List (ℕ × ℕ)) (n : ℕ) (hn : 8 ≤ n)
    (bound : ∀ a b, (a,b) ∈ records → a < n ∧ b < n)
    (hG : Acyclic (edgeGraph (originalEdges n records))) :
    let D := Nat.nthRoot 3 n
    let ell := Nat.nthRoot 3 (8*n^2)
    let scales := population_halving_printed_scales n hn
    let G := edgeGraph (originalEdges n records)
    ∃ H, cycleOriginalRun records n ell D bound scales.2.1 scales.2.2.1 hG = some H ∧
      H ⊆ candidates G ∧
      H.card ≤ (6*PathFour.computedHeight n+1+10*rankPopulationDecayFactor ell)*n+2 ∧
      (∀ s t, Reachable (augment G H) s t ↔ Reachable G s t) ∧
      ∀ s t, Reachable G s t → hopDist (augment G H) s t ≤ 7*D+4 := by
  let D := Nat.nthRoot 3 n
  let ell := Nat.nthRoot 3 (8*n^2)
  obtain ⟨hD,hell,hle,hWidth,hUncovered⟩ := population_halving_printed_scales n hn
  change n/ell ≤ D at hUncovered
  obtain ⟨out,hout⟩ := Option.isSome_iff_exists.mp (cycleCover_complete records n ell bound hell hle hG)
  obtain ⟨hLegal,hReach,hHop⟩ := DecodedCover.originalShortcuts_spec out.property hG D hD
  refine ⟨_,?_,hLegal,?_,hReach,?_⟩
  · exact Option.map_eq_some_iff.mpr ⟨out,hout,rfl⟩
  · exact (DecodedCover.originalShortcuts_card_population_halving out.property hG D hD).trans
      (population_card_at_scale n ell D hD hWidth)
  · intro s t hr
    exact (hHop s t hr).trans (by omega)

end GreedyShortcuts.ChainCoverFlow.SparseInput
