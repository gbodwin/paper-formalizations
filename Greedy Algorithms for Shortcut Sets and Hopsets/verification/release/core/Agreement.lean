import Link
import BatchWeighted

namespace GreedyShortcuts.Batch
set_option synthInstance.maxSize 512 in
theorem dag (k : ℕ) : CanonicalSegments.Acyclic (graph k) := by
  intro s p hp
  have := (graph_walk p hp).1
  omega
end GreedyShortcuts.Batch

namespace ShortcutRAM
open GreedyShortcuts DirectedPaths ChainForwardScore AnchoredCache Finset
variable {n m : ℕ}

/-- Every maximizing tie rule fits the actual cap. The trace is stationary
after stopping. No particular relationship of original labels to ranks is needed. -/
theorem every_trace (T : ChainDistance.Context (Fin n) (Fin m))
    (D : ℕ) (hD : 2 ≤ D) (hN : n ≤ (D+1)^3) (hm : m ≤ 8*D^2)
    (H : ℕ → Finset (Fin n × Fin n)) (legal : ∀ i, H i ⊆ candidates T.G)
    (stationary : ∀ i, T.stopped D (H i) → H (i+1) = H i)
    (greedyStep : ∀ i, ¬ T.stopped D (H i) →
      ∃ e ∈ candidates T.G, H (i+1) = insert e (H i) ∧
        ∀ f ∈ candidates T.G, T.potential (H (i+1)) ≤ T.potential (insert f (H i))) :
    ∃ t, t < min ((2^130+3)*(n+1)) (n*n+1) ∧ T.stopped D (H t) := by
  classical
  let A := T.algorithm D hD
  let X : ℕ → A.State := fun i => ⟨H i,legal i⟩
  have next (i : ℕ) : A.potential (X (i+1)).1 ≤ A.potential (A.step (X i)).1 := by
    by_cases hs : A.stopped (X i).1
    · rw [A.step_of_stopped _ hs]
      exact le_of_eq (congrArg T.potential (stationary i hs))
    obtain ⟨_,_,_,h⟩ := greedyStep i hs
    rw [FiniteThresholdGreedy.System.step,dite_eq_left hs]
    exact h _ (A.bestEdge _ hs).property.1
  have stable (i : ℕ) (hs : A.stopped (X i).1) : A.stopped (X (i+1)).1 := by
    change T.stopped D (H (i+1))
    rw [stationary i hs]
    exact hs
  have atBudget := A.trace_stopped_after_cubic_budget X next stable T.important.card D
    (2^126) (by omega) (by decide) (T.step_cubic_bounds_of_candidate D hD _
      (T.active_candidate D hD (by simpa using hN)))
  have small : 2*(2^126*T.important.card/D^2+1) ≤ 2^130*n+2 := by
    have hcount : T.important.card ≤ n*(8*D^2) :=
      (show T.important.card ≤ n*m from by simpa using T.important_card).trans
        (Nat.mul_le_mul_left n hm)
    have hdiv := Nat.div_le_div_right (c:=D^2) (Nat.mul_le_mul_left (2^126) hcount)
    rw [show 2^126*(n*(8*D^2)) = (2^129*n)*D^2 by ring,
      Nat.mul_div_cancel _ (pow_pos (by omega) _)] at hdiv
    omega
  have ex : ∃ i, T.stopped D (H i) := ⟨2*(2^126*T.important.card/D^2+1),atBudget⟩
  let t := Nat.find ex
  have ht : t ≤ 2^130*n+2 := (Nat.find_min' ex
    (show T.stopped D (H (2*(2^126*T.important.card/D^2+1))) from atBudget)).trans small
  have fresh (i : ℕ) (hi : i < t) : (H (i+1)).card = (H i).card+1 := by
    have hs := Nat.find_min ex hi
    obtain ⟨e,_,he,hbest⟩ := greedyStep i hs
    obtain ⟨f,hf,hlt⟩ := T.progress D hD _ hs
    have hlt' := (hbest f hf).trans_lt hlt
    rw [he] at hlt' ⊢
    apply card_insert_of_notMem
    intro hh
    rw [insert_eq_of_mem hh] at hlt'
    exact (lt_irrefl _ hlt')
  have lower (i : ℕ) (hi : i ≤ t) : i ≤ (H i).card := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [fresh i hi]
      exact Nat.succ_le_succ (ih (by omega))
  have upper : (H t).card ≤ n*n := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ (H t)
  have := lower t le_rfl
  exact ⟨t,by omega,Nat.find_spec ex⟩

/-- The semantic link from the machine arithmetic to the raw inserted
price, conditional on the displayed table representation invariant. -/
theorem cell_price (T : ChainDistance.Context (Fin n) (Fin m))
    (edge : Fin n → Fin n → Bool)
    (he : ∀ u v, edge u v = true ↔ T.G u v)
    (ho : ∀ u v, u ≠ v → edge u v = true → u < v)
    (H : Finset (Fin n × Fin n)) (hH : H ⊆ candidates T.G)
    (s t u v : Fin n) (hst : Reachable T.G s t) (huv : (u,v) ∈ candidates T.G)
    (input : Records) (M : Mem) (o a b h : E) :
    let c := Config.mk n input
    let P := ChainForwardScore.prepare T edge
    let A := cache P H
    o.eval c M = A[s.val][s.val][t.val].getD 0 →
    a.eval c M = A[s.val][s.val][u.val].getD (n+1) →
    b.eval c M = A[s.val][v.val][t.val].getD (n+1) →
    h.eval c M = (P.labels[u].toFinset ∩ P.labels[v].toFinset).card →
    o.eval c M ≤ n → a.eval c M ≤ n+1 → b.eval c M ≤ n+1 →
    (if P.labels[u] = P.labels[v] ∨ P.labels[v] = none ∨ startEntry P s v = v
      then (cell o a b h).eval c M else o.eval c M) = T.distance (insert (u,v) H) s t := by
  intro c P A h0 h1 h2 h3 bo ba bb
  have bh : h.eval c M ≤ 1 := by
    rw [h3]
    refine (Finset.card_le_card (Finset.inter_subset_left)).trans ?_
    cases P.labels[u] <;> simp
  rw [← after_eq T edge he ho H hH s t u v hst huv]
  change _ = after P A s t u v
  unfold after
  split
  · rw [machine_cell c M o a b h _ _ bo h1 h2 bh ba bb,h0,h3]
    generalize A[s.val][s.val][u.val] = x at h1 ⊢
    generalize A[s.val][v.val][t.val] = y at h2 ⊢
    cases x <;> cases y <;> rfl
  · exact h0
end ShortcutRAM
