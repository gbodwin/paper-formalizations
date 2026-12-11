import OnlineReachabilityPreservers.HalfSixShiftedReflectionBoundaryError
import OnlineReachabilityPreservers.HalfFiveLocalOppositeCliqueAudit

namespace SimpleGraph.Walk

variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}

/-- Add a prescribed directed value along the steps of a walk. -/
def phaseWeight (weight : V → V → A) : {u v : V} → G.Walk u v → A
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ tail => weight u v + phaseWeight weight tail

theorem phaseWeight_append (weight : V → V → A) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    phaseWeight weight (p.append q) = phaseWeight weight p + phaseWeight weight q := by
  induction p with
  | nil => simp [phaseWeight]
  | cons step tail ih =>
      simp only [SimpleGraph.Walk.cons_append, phaseWeight, ih]
      rw [add_assoc]

theorem phaseWeight_eq_sub_of_potential (weight : V → V → A) (potential : V → A)
    (rule : ∀ u v, G.Adj u v → potential v - potential u = weight u v) {u v : V}
    (walk : G.Walk u v) : phaseWeight weight walk = potential v - potential u := by
  induction walk with
  | nil => simp [phaseWeight]
  | cons step tail ih =>
      rw [phaseWeight, ← rule _ _ step, ih]
      abel

theorem phaseWeight_copy (weight : V → V → A) {u v u' v' : V}
    (p : G.Walk u v) (start : u = u') (finish : v = v') :
    phaseWeight weight (p.copy start finish) = phaseWeight weight p := by
  subst u'
  subst v'
  simp

end SimpleGraph.Walk

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

/-- Edge values are differences of vertex potentials exactly when
every closed walk has total weight zero. -/
theorem exists_phasePotential_iff_closed_walks {V A : Type*} [AddCommGroup A] (G : SimpleGraph V)
    (weight : V → V → A) :
    (∃ potential : V → A, ∀ u v, G.Adj u v → potential v - potential u = weight u v) ↔
      ∀ u (walk : G.Walk u u), walk.phaseWeight weight = 0 := by
  constructor
  · rintro ⟨potential, rule⟩ u walk
    rw [SimpleGraph.Walk.phaseWeight_eq_sub_of_potential weight potential rule, sub_self]
  · intro closed
    classical
    let root (v : V) := (G.connectedComponentMk v).out
    have reachable (v : V) : G.Reachable (root v) v :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
    let path (v : V) : G.Walk (root v) v := Classical.choice (reachable v)
    refine ⟨fun v => (path v).phaseWeight weight, ?_⟩
    intro u v edge
    have bases : root u = root v :=
      congrArg Quot.out (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj edge)
    let p := (path u).copy bases rfl
    have pValue : p.phaseWeight weight = (path u).phaseWeight weight :=
      SimpleGraph.Walk.phaseWeight_copy weight (path u) bases rfl
    let q := path v
    let back := q.reverse
    let step : G.Walk u v := .cons edge .nil
    have first := closed (root v) ((p.append step).append back)
    have second := closed (root v) (q.append back)
    rw [SimpleGraph.Walk.phaseWeight_append, SimpleGraph.Walk.phaseWeight_append] at first
    rw [SimpleGraph.Walk.phaseWeight_append] at second
    have equal := add_right_cancel (first.trans second.symm)
    have stepValue : step.phaseWeight weight = weight u v := by simp [step, SimpleGraph.Walk.phaseWeight]
    rw [stepValue, pValue] at equal
    change q.phaseWeight weight - (path u).phaseWeight weight = weight u v
    rw [← equal]
    abel


/-- Reverse the value when the row has negative phase sign. -/
def phaseSignedValue {A : Type*} [AddCommGroup A] (sign : Bool) (value : A) : A :=
  if sign then value else -value

/-- On an oppositely signed graph, prescribed sums on edges admit
vertex labels precisely when the resulting signed edge values sum
to zero on closed walks. -/
theorem exists_phaseLabels_with_edge_sums_iff {V A : Type*} [AddCommGroup A] (G : SimpleGraph V)
    (sign : V → Bool) (target : V → V → A) (different : ∀ u v, G.Adj u v → sign u ≠ sign v) :
    (∃ label : V → A, ∀ u v, G.Adj u v → label u + label v = target u v) ↔
      ∀ u (walk : G.Walk u u), walk.phaseWeight (fun u v => phaseSignedValue (sign v) (target u v)) = 0 := by
  rw [← exists_phasePotential_iff_closed_walks]
  constructor
  · rintro ⟨label, rule⟩
    refine ⟨fun u => phaseSignedValue (sign u) (label u), ?_⟩
    intro u v adj
    have unlike := different u v adj
    have result := rule u v adj
    cases su : sign u <;> cases sv : sign v <;> simp [su, sv] at unlike
    · simp [phaseSignedValue, su, sv, ← result]
      abel
    · simp [phaseSignedValue, su, sv, ← result]
      abel
  · rintro ⟨potential, rule⟩
    refine ⟨fun u => phaseSignedValue (sign u) (potential u), ?_⟩
    intro u v adj
    have unlike := different u v adj
    have result := rule u v adj
    cases su : sign u <;> cases sv : sign v <;> simp [su, sv] at unlike
    · simp [phaseSignedValue, su, sv] at result ⊢
      rw [← result]
      abel
    · simp [phaseSignedValue, su, sv] at result ⊢
      apply neg_injective
      rw [← result]
      abel


/-- Modular origin sums on an oppositely signed row graph can be
solved exactly when the signed target values vanish on closed walks. -/
theorem exists_phaseOrigins_of_closed_walks {V : Type*} {L : ℕ} (G : SimpleGraph V)
    (positive : 0 < L) (sign : V → Bool) (target : V → V → ZMod L)
    (different : ∀ u v, G.Adj u v → sign u ≠ sign v)
    (closed : ∀ u (walk : G.Walk u u),
      walk.phaseWeight (fun u v => phaseSignedValue (sign v) (target u v)) = 0) :
    ∃ origin : V → Fin L, ∀ u v, G.Adj u v →
      (↑(origin u).val : ZMod L) + ↑(origin v).val = target u v := by
  let : NeZero L := ⟨positive.ne'⟩
  obtain ⟨label, rule⟩ := (exists_phaseLabels_with_edge_sums_iff G sign target different).mpr closed
  exact ⟨fun u => ⟨(label u).val, (label u).val_lt⟩, by simpa using rule⟩

private theorem phase_origin_rank_residue {L h a b : ℕ} (positive : 0 < L)
    (rule : (a : ZMod L) + (b : ZMod L) = -((h : ZMod L) + 1)) :
    (h + (a + b)) % L = L - 1 := by
  have left : (↑(h + (a + b)) : ZMod L) + 1 = 0 := by
    push_cast
    rw [rule]
    abel
  have right : (↑(L - 1) : ZMod L) + 1 = 0 := by
    have exactSum : L - 1 + 1 = L := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr positive.ne')
    have cast := congrArg (fun k : ℕ => (k : ZMod L)) exactSum
    simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] using cast
  have congruent : (h + (a + b)) ≡ L - 1 [MOD L] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_right_cancel (left.trans right.symm))
  exact (show (h + (a + b)) % L = (L - 1) % L from congruent).trans (Nat.mod_eq_of_lt (by omega))

local notation "Before" => SourceAudit.BeforeIn

/-- Bounded reflected rank errors are sufficient also on cyclic
opposite row graphs when the signed origin sums are consistent on
closed walks. -/
theorem exists_halfSixBoundedReflectionError_of_closed_walks {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (positive : 0 < L) (T : ℕ)
    (sign : Fin r → Bool) (center : Fin r → Fin r → ℕ)
    (different : ∀ i j, (halfSixOppositeComparisonGraph rows).Adj i j → sign i ≠ sign j)
    (near : ∀ i j, (halfSixOppositeComparisonGraph rows).Adj i j → ∀ x,
      x ∈ rows i → x ∈ rows j →
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
      (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T)
    (closed : ∀ i (walk : (halfSixOppositeComparisonGraph rows).Walk i i),
      walk.phaseWeight (fun u v => phaseSignedValue (sign v) (-((center u v : ZMod L) + 1))) = 0) :
    ∃ origin : Fin r → Fin L, HalfSixBoundedReflectionError rows origin sign T := by
  obtain ⟨origin, rules⟩ := exists_phaseOrigins_of_closed_walks
    (halfSixOppositeComparisonGraph rows) positive sign
      (fun u v => -((center u v : ZMod L) + 1)) different closed
  refine ⟨origin, ?_⟩
  intro i j x y apart forward reverse
  have linked : (halfSixOppositeComparisonGraph rows).Adj i j := ⟨apart, x, y, forward, reverse⟩
  let h := center i j + ((origin i).val + (origin j).val)
  have modulus : h % L = L - 1 := phase_origin_rank_residue positive (rules i j linked)
  have first := (near i j linked x forward.1 reverse.2.1).1
  have second := (near i j linked y forward.2.1 reverse.1).2
  exact ⟨different i j linked, h, modulus, by dsimp only [h]; omega, by dsimp only [h]; omega⟩


/-- Consistent edge targets on an oppositely signed row graph
allow the bounded-error cleaner, including on cyclic graphs. -/
theorem regularization_list_output_average_half_six_of_reflection_closed_walks
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L) (T span : ℕ)
    (sign : Fin r → Bool) (center : Fin r → Fin r → ℕ)
    (different : ∀ i j, (halfSixOppositeComparisonGraph rows).Adj i j → sign i ≠ sign j)
    (near : ∀ i j, (halfSixOppositeComparisonGraph rows).Adj i j → ∀ x,
      x ∈ rows i → x ∈ rows j →
      center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
      (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T)
    (closed : ∀ i (walk : (halfSixOppositeComparisonGraph rows).Walk i i),
      walk.phaseWeight (fun u v => phaseSignedValue (sign v) (-((center u v : ZMod L) + 1))) = 0)
    (short : ∀ i x y, ThreeBridgeCornerPairOn rows i x y →
      (rows i).idxOf y - (rows i).idxOf x ≤ span)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := min L (2 * T) * M + ∑ i, let clipped := min (min L span) (rows i).length
        clipped * (clipped - 1) / 2 + ((rows i).length - clipped) * clipped
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  obtain ⟨origin, reflected⟩ :=
    exists_halfSixBoundedReflectionError_of_closed_walks rows positive T sign center different near closed
  exact regularization_list_output_average_half_six_of_signed_reflection_error rows simple half positive
    origin sign T span reflected short rowSupport mass degree debit


/-- Reverse pairs on a four-cycle. The optional private label changes
one reflected sum while preserving the opposite row graph. -/
def reflectionFourCycleRows (padded : Bool) : Fin 4 → List (Fin 9) :=
  ![if padded then [6, 7, 8, 0, 1] else [6, 7, 0, 1], [1, 0, 2, 3], [3, 2, 4, 5], [5, 4, 7, 6]]

local instance (padded : Bool) (i : Fin 4) (x y : Fin 9) :
    Decidable (Before (reflectionFourCycleRows padded) i x y) := by
  unfold SourceAudit.BeforeIn
  infer_instance

set_option maxRecDepth 65536 in
private theorem reflectionFourCycle_prefix_checked :
    ∀ (padded : Bool) (fuel river last : Fin 4) (x z y : Fin 9), last < river →
      Before (reflectionFourCycleRows padded) river x y →
      Before (reflectionFourCycleRows padded) last z y →
      SourceAudit.rainbowSearch (reflectionFourCycleRows padded) fuel.val
        ((List.finRange 4).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

theorem reflectionFourCycleRows_halfFree (padded : Bool) (cutoff : ℕ) :
    HalfBridgeFree (Before (reflectionFourCycleRows padded)) cutoff :=
  SourceAudit.halfFree_of_no_earlier_last_rainbow_prefix
    (reflectionFourCycleRows padded) (reflectionFourCycle_prefix_checked padded) cutoff

local instance (padded : Bool) (i j : Fin 4) :
    Decidable ((halfSixOppositeComparisonGraph (reflectionFourCycleRows padded)).Adj i j) := by
  unfold halfSixOppositeComparisonGraph HalfSixOppositeRows
  change Decidable (i ≠ j ∧ ∃ x y, Before (reflectionFourCycleRows padded) i x y ∧
    Before (reflectionFourCycleRows padded) j y x)
  infer_instance

set_option maxRecDepth 65536 in
theorem reflectionFourCycleRows_graph :
    ∀ (padded : Bool) (i j : Fin 4),
      (halfSixOppositeComparisonGraph (reflectionFourCycleRows padded)).Adj i j ↔
        j = i + 1 ∨ i = j + 1 := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem reflectionFourCycleRows_aligned :
    HalfSixOppositeReflectionAligned (reflectionFourCycleRows false)
      (fun _ => (0 : Fin 4)) ![true, false, true, false] := by
  unfold HalfSixOppositeReflectionAligned
  decide +kernel

private theorem reflectionFourCycle_incompatible_targets :
    ∀ (a b c d : Fin 4), ((3 + a.val) + (1 + b.val)) % 4 = 3 →
      ((2 + b.val) + (1 + c.val)) % 4 = 3 →
      ((2 + c.val) + (1 + d.val)) % 4 = 3 →
      ((2 + d.val) + (1 + a.val)) % 4 = 3 → False := by
  decide +kernel

/-- Padding one row changes an edge sum by one modulo four, which
cannot be reconciled around the cycle. -/
theorem reflectionFourCycleRows_padded_no_alignment :
    ¬ ∃ origin : Fin 4 → Fin 4, ∃ sign : Fin 4 → Bool,
      HalfSixOppositeReflectionAligned (reflectionFourCycleRows true) origin sign := by
  rintro ⟨origin, sign, fits⟩
  have a := (fits 0 1 0 1 (by decide) (by decide +kernel) (by decide +kernel)).2.2
  have b := (fits 1 2 2 3 (by decide) (by decide +kernel) (by decide +kernel)).2.2
  have c := (fits 2 3 4 5 (by decide) (by decide +kernel) (by decide +kernel)).2.2
  have d := (fits 3 0 7 6 (by decide) (by decide +kernel) (by decide +kernel)).2.2
  exact reflectionFourCycle_incompatible_targets (origin 0) (origin 1) (origin 2) (origin 3) a b c d

end OnlineReachabilityPreservers
