import Weighted.Budget
noncomputable section
namespace PolynomialVFT.Weighted
open SimpleGraph Finset VFTSpanners Propagation Ledger
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V]

/-- No weights are available here. The only branch reads a reachability bit.
An accepted edge is output by one cons at the same step as the arc update. -/
def emit (t : ℕ) : List (Sym2 V) → State V × List (Sym2 V)
  | [] => ((vertical univ t).toList.foldl push (initRows (nodes univ t) (sources V)),[])
  | e::l =>
    let z := emit t l
    if ask t z.1 e then z else ((additions univ t e).toList.foldl push z.1,e::z.2)

theorem emit_ok (t : ℕ) (l : List (Sym2 V)) (hl : l.Nodup) :
    (emit t l).1 = process t l ∧ (emit t l).2.toFinset = run (hop t) l ∧
      (emit t l).2.Nodup := by
  induction l with
  | nil => simp [emit,process,run]
  | cons e l ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hl
    obtain ⟨hz,ho,hd⟩ := ih hn
    have hq := decision (process_spec t l hn).1 e
    have hh : e ∉ (emit t l).2 := by
      intro hm
      have hr := List.mem_toFinset.mpr hm
      rw [ho] at hr
      exact he (List.mem_toFinset.mp (subset_run _ _ hr))
    by_cases ha : ask t (process t l) e = true
    · simp [emit,process,run,hz,ha,hq,ho,hd]
    simp only [emit,process,hz,ite_eq_right ha,run,ite_eq_left (hq.mpr ha),
      List.toFinset_cons,ho,List.nodup_cons,hh,hd,not_false_eq_true,and_self]

/-- The input is an edge enumeration of G. Sort, process, and return the
chosen list with the normalized unit-operation charge. -/
def algorithm (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ) : List (Sym2 V) × ℕ :=
  let n := Fintype.card V
  let E := G.edgeFinset.toList
  let s := sort (fun e d => decide (w d ≤ w e)) (depth n) E
  let z := emit (2*k-1) s.1
  (z.2,z.1.paid + s.1.length + (s.2 + 4*(n*(2*k)) + (8+4*(2*k))*E.length))

theorem page4 (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e)
    {k U : ℕ} (hk : 1 ≤ k) (hu : Fintype.card V^(k+1) ≤ U^k) :
    let z := algorithm G w k
    z.1.Nodup ∧ z.1.toFinset = (output G w (hop (2*k-1))).edgeFinset ∧
    Stretch G (edgeGraph z.1.toFinset) w (2*k-1) 0 ∧
    z.1.length^k ≤ 2^k*Fintype.card V^(k+1) ∧ z.2 ≤ 226*k*Fintype.card V*U := by
  let n := Fintype.card V
  let E := G.edgeFinset.toList
  let cmp := fun e d => decide (w d ≤ w e)
  let s := sort cmp (depth n) E
  have hm : E.length ≤ n^2 := by simpa [E,n] using edges G
  have hs : s.1 = greedyInput G w := (sort_ok cmp (depth n) E (enough hm)).1
  have hc := (sort_ok cmp (depth n) E (enough hm)).2
  have hbudget : s.2 + 4*(n*(2*k)) + (8+4*(2*k))*E.length ≤ 37*k*n*U :=
    (Nat.add_le_add_right (Nat.add_le_add_right hc _) _).trans (budget hk hu hm)
  have hn := (greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList
  obtain ⟨hz,ho,hd⟩ := emit_ok (2*k-1) _ hn
  obtain ⟨ht,ha,hp⟩ := speed G w hw hk hu
  rw [label_eq] at ha
  unfold algorithm
  dsimp only
  change (emit (2*k-1) s.1).2.Nodup ∧ (emit (2*k-1) s.1).2.toFinset =
    (output G w (hop (2*k-1))).edgeFinset ∧
    Stretch G (edgeGraph (emit (2*k-1) s.1).2.toFinset) w (2*k-1) 0 ∧
    (emit (2*k-1) s.1).2.length^k ≤ 2^k*n^(k+1) ∧
    (emit (2*k-1) s.1).1.paid + s.1.length +
      (s.2 + 4*(n*(2*k)) + (8+4*(2*k))*E.length) ≤ 226*k*n*U
  rw [hs,hz,ho,label_eq,← List.toFinset_card_of_nodup hd,ho]
  exact ⟨hd,rfl,ht,ha,(Nat.add_le_add hp hbudget).trans_eq (by unfold n;ring)⟩

end PolynomialVFT.Weighted
