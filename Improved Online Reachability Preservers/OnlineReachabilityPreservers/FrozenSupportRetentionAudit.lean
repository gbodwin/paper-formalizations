import OnlineReachabilityPreservers.FrozenClippingMarginAudit

/-! An obstruction to cleaning arbitrary bridge-free inputs by incidence
deletion and reordering with the original averages. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open BigOperators

private theorem frozen_padded_load_bound {b t : ℕ} (large : 5 ≤ t)
    (loads : Fin (b + t * b) → ℕ) (capped : ∀ i, loads i ≤ 4 * t)
    (singletons : ∀ i : Fin (t * b), loads (Fin.natAdd b i) ≤ 1) :
    (∑ i, loads i) ≤ 5 * t * b ∧
      ((∀ i, 0 < loads i → t ≤ 4 * loads i) → (∑ i, loads i) ≤ 4 * t * b) := by
  have coreMass : (∑ i : Fin b, loads (Fin.castAdd (t * b) i)) ≤ 4 * t * b := by
    calc
      _ ≤ ∑ _ : Fin b, 4 * t := Finset.sum_le_sum (fun i _ => capped (Fin.castAdd (t * b) i))
      _ = _ := by simp [Nat.mul_comm]
  have restMass : (∑ i : Fin (t * b), loads (Fin.natAdd b i)) ≤ t * b := by
    calc
      _ ≤ ∑ _ : Fin (t * b), 1 := Finset.sum_le_sum (fun i _ => singletons i)
      _ = _ := by simp
  rw [Fin.sum_univ_add]
  refine ⟨(Nat.add_le_add coreMass restMass).trans (by ring_nf; omega), ?_⟩
  intro lower
  have empty (i : Fin (t * b)) : loads (Fin.natAdd b i) = 0 := by
    by_contra present
    have := lower _ (Nat.pos_of_ne_zero present)
    have := singletons i
    omega
  simpa [empty] using coreMass

/-- Regular cores of width `t^2` with disjoint singleton padding have
exact average `t`. Preserving each original support and imposing only
the original upper length cap keeps a fraction at most `5/(t+1)`.
With both length caps, the factor improves to `4/(t+1)` for `t ≥ 5`.
Empty rows represent deleted paths, so neither bound imposes regularity
on omitted labels or paths. The same bound holds for retaining vertex
incidences without copying original vertex labels. -/
theorem exists_fullFree_support_reordering_frozen_loss (t k : ℕ) (large : 5 ≤ t) :
    ∃ b : ℕ, 0 < b ∧ ∃ paths : Fin (b + t * b) → List (Fin (b + t * b)),
      Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
      BridgeFree (SourceAudit.BeforeIn paths) k ∧
      (∑ i, (paths i).length) = t*(b + t * b) ∧
      (∃ best : Fin b → List (Fin b), Function.Injective best ∧
        (∀ i, best i ≠ [] ∧ (best i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn best) k ∧
        frozenListCaps (b + t * b) (b + t * b) (t*(b + t * b)) best ∧
        (∑ i, (best i).length) = 4 * t * b ∧
        ∀ i : Fin b, ((best i).map (Fin.castAdd (t * b))).Sublist (paths (Fin.castAdd (t * b) i))) ∧
      (∀ clean : Fin (b + t * b) → List (Fin (b + t * b)),
        (∀ i, (clean i).Nodup) →
        (∀ i, (clean i).toFinset ⊆ (paths i).toFinset) →
        (∀ i, (clean i).length ≤ 4 * t) →
        (∑ i, (clean i).length) ≤ 5 * t * b ∧
          ((∀ i, clean i ≠ [] → t ≤ 4*(clean i).length) →
            (∑ i, (clean i).length) ≤ 4 * t * b)) ∧
      (∀ degrees : Fin (b + t * b) → ℕ,
        (∀ v, degrees v ≤ (occurrences (fun i => (paths i).toFinset) v).card) →
        (∀ v, degrees v ≤ 4 * t) →
        (∑ v, degrees v) ≤ 5 * t * b ∧
          ((∀ v, 0 < degrees v → t ≤ 4 * degrees v) → (∑ v, degrees v) ≤ 4 * t * b)) := by
  have width : 2 ≤ t^2 := by nlinarith
  obtain ⟨b, bPos, _, core, unique, valid, free, length, degree, _, prefixDegree⟩ :=
    exists_regular_fullFree_path_family_with_regular_prefixes (t^2) (max k 2) width
  obtain ⟨distinct, wellFormed, preserved, _, padding, _, paddingDegree, mass⟩ :=
    disjointSingletonPadding_regularCore (m := t * b) core bPos (by positivity) unique
      valid (k := k) (fun _ h => free (h.trans (le_max_left _ _))) length degree
  refine ⟨b, bPos, disjointSingletonPadding core (t * b), distinct, wellFormed, preserved, ?_, ?_, ?_, ?_⟩
  · rw [mass]
    ring
  · let best (i : Fin b) := (core i).take (4 * t)
    have fits : 4 * t ≤ t^2 := by nlinarith
    have sub (i : Fin b) : (best i).Sublist (core i) := List.take_sublist _ _
    have simple (i : Fin b) := (sub i).nodup (valid i).2
    have size (i : Fin b) : (best i).length = 4 * t := by
      simp [best, length, fits]
    have bestFree : BridgeFree (SourceAudit.BeforeIn best) (max k 2) := by
      intro d h
      refine ⟨fun bridge => (free h).false ?_⟩
      exact bridge.mapVertices id Function.injective_id
        (fun i _ _ step => listBefore_of_sublist (valid i).2 (sub i) step)
    have bestDistinct : Function.Injective best := by
      intro i j equal
      by_contra apart
      have zero : 0 < (best i).length := by rw [size]; omega
      have one : 1 < (best i).length := by rw [size]; omega
      let x := (best i)[0]
      let y := (best i)[1]
      have step : SourceAudit.BeforeIn best i x y := by
        refine ⟨List.getElem_mem zero, List.getElem_mem one, ?_⟩
        dsimp [x, y]
        rw [(simple i).idxOf_getElem, (simple i).idxOf_getElem]
        decide
      have step' : SourceAudit.BeforeIn best j x y := by
        simpa only [SourceAudit.BeforeIn, ← equal] using step
      exact no_parallel_list_steps bestFree.halfFree (le_max_right _ _) apart step step'
    have degreeBest : ∀ v, (occurrences (fun i => (best i).toFinset) v).card = 4 * t :=
      prefixDegree _ fits
    have budgetPos : (0 : ℝ) < ((b + t * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b + t * b)
    have lower : ((t*(b + t * b) : ℕ) : ℝ) / (4*((b + t * b : ℕ) : ℝ)) ≤ ((4 * t : ℕ) : ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      push_cast
      have nonneg : 0 ≤ (t : ℝ)*(b + (t : ℝ)*b) := by positivity
      nlinarith
    have upper : ((4 * t : ℕ) : ℝ) ≤ 4*((t*(b + t * b) : ℕ) : ℝ) / ((b + t * b : ℕ) : ℝ) := by
      apply (le_div_iff₀ budgetPos).mpr
      push_cast
      ring_nf
      exact le_rfl
    refine ⟨best, bestDistinct, fun i => ⟨?_, simple i⟩,
      (fun _ h => bestFree (h.trans (le_max_left _ _))), ?_, ?_, ?_⟩
    · apply List.length_pos_iff.mp
      rw [size]
      omega
    · exact ⟨fun v => by rw [degreeBest]; exact ⟨lower, upper⟩,
        fun i => by rw [size]; exact ⟨lower, upper⟩⟩
    · simp [size, Nat.mul_comm]
    · intro i
      simpa [disjointSingletonPadding] using (sub i).map (Fin.castAdd (t * b))
  · intro clean simple inside capped
    have restShort (i : Fin (t * b)) : (clean (Fin.natAdd b i)).length ≤ 1 := by
      rw [← padding i, ← List.toFinset_card_of_nodup (simple _),
        ← List.toFinset_card_of_nodup (wellFormed _).2]
      exact Finset.card_le_card (inside _)
    obtain ⟨upper, withLower⟩ := frozen_padded_load_bound large (fun i => (clean i).length) capped restShort
    exact ⟨upper, fun lower => withLower (fun i present => lower i (List.length_pos_iff.mp present))⟩
  · intro degrees inside capped
    exact frozen_padded_load_bound large degrees capped
      (fun i => (inside (Fin.natAdd b i)).trans (paddingDegree i).le)

end OnlineReachabilityPreservers
