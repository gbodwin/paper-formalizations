import Oracle.Reduction

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {D : ℕ}

theorem small_work {m : ℕ} (h : m ≤ D) (c : ℕ) :
    3*m^2 ≤ 300000*m*D^2*(budget m c)^3 := by
  have p : 0 < budget m c := by have := budget_large m c; omega
  apply le_trans _ (Nat.le_mul_of_pos_right (300000*m*D^2) (show 0 < (budget m c)^3 by positivity))
  have a : m ≤ D^2 := h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  nlinarith [Nat.mul_le_mul_left m a]

/-- The logarithm depends on the local size even for an ambient degree cap
larger than the number of vertices to be learned. -/
theorem local16 (r : V) (X : Finset V) (hd : 0 < D) (c : ℕ) :
    let m := X.card
    Solves (fun G => Star G r X ∧ Bound G D) (fun G => Spanning G r X)
      (300000*m*D^2*(budget m c)^3) (1/((m:ℚ)+1)^c) := by
  intro m
  by_cases d : D ≤ m+1
  · exact (lemma16 hd (boost (budget m c)) r X).weaken
      (cost_small hd (budget_large m c)) (high28 d c)
  · apply ((base X r).restrict (fun _ h => h.1)).weaken _ (by positivity)
    exact (show X.card^2 ≤ 3*m^2 by unfold m; omega).trans (small_work (by omega) _)

theorem local29 (r : V) (X : Finset V) (hd : 0 < D) (c : ℕ) :
    let m := X.card
    Solves (fun G => (Star G r X ∧ Bound G D) ∧ Geodetic G) (fun G f => f = induced X G)
      (301000*m*D^2*(budget m c)^3) (1/((m:ℚ)+1)^c) := by
  intro m
  by_cases d : D ≤ m+1
  · exact (via_reduction hd (boost (budget m c)) r X).weaken
      (queries28 hd (budget_large m c)) (high28 d c)
  · have q : Learns (fun G => Star G r X) (induced X) (3*X.card^2) := by
      apply (claim12 X r).post
      intro G _ H _ e
      funext u v
      exact propext (and_congr_right fun a => and_congr_right fun b =>
        iff_of_eq (congrFun (congrFun e ⟨u,a⟩) ⟨v,b⟩).symm)
    have budget_bound : 3*X.card^2 ≤ 301000*m*D^2*(budget m c)^3 := by
      apply (small_work (m := m) (D := D) (by omega) c).trans
      gcongr; norm_num
    apply Solves.weaken (k := 3*X.card^2) (e := 0) _ budget_bound (by positivity)
    refine Learns.solve (f := induced X) ?_ (fun _ _ => rfl)
    exact q.restrict fun _ h => h.1.1
end
end Oracle
