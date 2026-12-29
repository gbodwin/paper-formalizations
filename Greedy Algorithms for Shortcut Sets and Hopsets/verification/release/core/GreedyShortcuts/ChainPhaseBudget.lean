import GreedyShortcuts.ChainGreedy

/-! Sum genuine per-step raw drops over an active phase. A local edge
certificate suffices under any maximizing tie rule. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem phase_budget_of_candidate (H : ℕ → Finset (V × V)) (L C gain steps : ℕ)
    (hstart : T.stopped L (H 0))
    (hbest : ∀ i < steps, ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)))
    (hcert : ∀ i < steps, ∃ e ∈ candidates T.G,
      gain ≤ C*(T.potential (H i) - T.potential (insert e (H i)))) :
    steps*gain ≤ C*T.important.card*L := by
  have hstep (i : ℕ) (hi : i < steps) : gain+C*T.potential (H (i+1)) ≤ C*T.potential (H i) := by
    obtain ⟨e,he,hg⟩ := hcert i hi
    have hm := hbest i hi e he
    have hmono := hm.trans (T.potential_antitone (subset_insert e (H i)))
    have hdrop := hg.trans (Nat.mul_le_mul_left C (Nat.sub_le_sub_left hm _))
    have hadd := Nat.add_le_add_right hdrop (C*T.potential (H (i+1)))
    simpa only [← Nat.mul_add, Nat.sub_add_cancel hmono] using hadd
  have hsum : ∀ j ≤ steps, j*gain+C*T.potential (H j) ≤ C*T.potential (H 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      calc
        (j+1)*gain+C*T.potential (H (j+1)) = j*gain+(gain+C*T.potential (H (j+1))) := by ring
        _ ≤ j*gain+C*T.potential (H j) := Nat.add_le_add_left (hstep j (by omega)) _
        _ ≤ _ := ih (by omega)
  have hupper : T.potential (H 0) ≤ T.important.card*L := by
    unfold potential
    exact (Finset.sum_le_sum (fun st hst => hstart st hst)).trans_eq (by simp)
  simpa only [Nat.mul_assoc] using (Nat.le_add_right (steps*gain) _).trans
    ((hsum steps le_rfl).trans (Nat.mul_le_mul_left C hupper))

theorem run_half_phase_stopped_of_certificate (D : ℕ) (hD : 2 ≤ D) (L start C gain : ℕ)
    (hcut : D ≤ L/2) (hgain : 0 < gain) (hstart : T.stopped L ((T.algorithm D hD).run start).1)
    (hcert : ∀ H ⊆ candidates T.G, ((T.algorithm D hD).run start).1 ⊆ H →
      ¬T.stopped (L/2) H → ∃ e ∈ candidates T.G,
        gain ≤ C*(T.potential H - T.potential (insert e H))) :
    let rounds := C*T.important.card*L/gain+1
    T.stopped (L/2) ((T.algorithm D hD).run (start+rounds)).1 := by
  let A := T.algorithm D hD
  let H := fun i : ℕ => (A.run (start+i)).1
  let budget := C*T.important.card*L
  let rounds := budget/gain+1
  change T.stopped (L/2) (H rounds)
  by_contra hend
  have hmono : Monotone H := by
    apply monotone_nat_of_le_succ
    intro i
    rw [show H (i+1) = (A.step (A.run (start+i))).1 by
      simp only [H, Nat.add_succ, FiniteThresholdGreedy.System.run_succ]]
    exact A.subset_step _
  have hbad (i : ℕ) (hi : i < rounds) : ¬T.stopped (L/2) (H i) :=
    fun h => hend (T.stopped_mono _ (hmono hi.le) h)
  have hactive (i : ℕ) (hi : i < rounds) : ¬A.stopped (H i) :=
    fun h => hbad i hi (fun st hs => (h st hs).trans hcut)
  have hbest (i : ℕ) (hi : i < rounds) (e : V × V) (he : e ∈ candidates T.G) :
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)) := by
    let S := A.run (start+i)
    have hmin : T.potential (insert (A.bestEdge S (hactive i hi)).1 S.1) ≤
        T.potential (insert e S.1) := (A.bestEdge S (hactive i hi)).2.2 e he
    simpa only [H, Nat.add_succ, FiniteThresholdGreedy.System.run_succ,
      FiniteThresholdGreedy.System.step, dite_eq_left (hactive i hi), S] using hmin
  have h := T.phase_budget_of_candidate H L C gain rounds
    (by simpa only [H, Nat.add_zero] using hstart) hbest (fun i hi =>
      hcert (H i) (A.run (start+i)).2 (by simpa only [H, Nat.add_zero] using hmono (Nat.zero_le i)) (hbad i hi))
  have hlt := (Nat.div_lt_iff_lt_mul hgain).mp (Nat.lt_succ_self (budget/gain))
  exact (Nat.not_lt_of_ge h) hlt

end GreedyShortcuts.ChainDistance.Context
