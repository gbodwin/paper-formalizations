import Weighted.Optimal
namespace Directed.Weighted
open Finset
variable {V E I J Z K : Type} [Fintype V] [LinearOrder V] [Fintype E] [LinearOrder E]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  (G : V → V → Prop) [DecidableRel G] (g : Edge.Graph V E) (D : Finset (V × V))

abbrev Optimizer (I J Z K : Type) :=
  (Index I J Z → Row I J Z) → (I → K) → Option (I → K)

def Contract (solver : Optimizer I J Z K) [Fintype I]
    (M : Index I J Z → Row I J Z) (c : I → K) : Prop :=
    match solver M c with
    | none => ¬ ∃ w : I → K, ∃ d, Holds M w d
    | some w => Minimizes M c w

omit [FloorSemiring K] in
theorem contract_exists [Fintype I] [DecidableEq I] {R : Finset (Finset I)}
    {M : Index I J Z → Row I J Z} {c : I → K} (e : Exact M R K) (hc : ∀ i, 0 ≤ c i) :
    ∃ solver, Contract solver M c := by
  by_cases bad : ∅ ∈ R
  · refine ⟨fun _ _ => none,?_⟩
    change ¬ ∃ w : I → K, ∃ d, Holds M w d
    rintro ⟨w,p⟩
    exact ((e w).mp p).2.no_empty bad
  obtain ⟨w,t⟩ := (feasible e hc).mpr bad
  exact ⟨fun _ _ => some w,t⟩

def Result (I K : Type) := Option ((I → K) × Plan (Finset I))

def Approximates [Fintype I] [DecidableEq I] (n C : ℕ) (R : Finset (Finset I)) (c : I → K)
    (out : Result I K) : Prop :=
  match out with
  | none => ∅ ∈ R
  | some (w,P) =>
      (∃ f : ↥R → K, Optimal c w f) ∧
      ∀ r s : K, 1 ≤ r → (n:K) ≤ r^3 → 0 ≤ s → ∑ i, w i ≤ s^2 →
        Good C n (bound n) P (Hits R) (Ratio R n c r s)

def vertexCut (solver : Optimizer V ↥D V K) (c : V → K) (C : ℕ) : Result V K :=
  (solver (vertexRows G D) c).map fun w => (w,vertex G c w C)

def edgeCut (solver : Optimizer E ↥D (V ⊕ E) K) (c : E → K) (C : ℕ) : Result E K :=
  (solver (edgeRows g D) c).map fun w => (w,edge g c w C)

omit [FloorSemiring K] in
theorem impossible [Fintype I] [DecidableEq I] {R : Finset (Finset I)}
    {M : Index I J Z → Row I J Z} {c : I → K} (e : Exact M R K) (hc : ∀ i, 0 ≤ c i)
    (h : ¬ ∃ w : I → K, ∃ d, Holds M w d) : ∅ ∈ R := by
  by_contra no
  obtain ⟨u,q⟩ := (feasible e hc).mpr no
  exact h ⟨u,q.1⟩

theorem vertexCut_spec {solver : Optimizer V ↥D V K} {c : V → K}
    (h : Contract solver (vertexRows G D) c) (hc : ∀ i, 0 ≤ c i) (C : ℕ) (hn : 1 ≤ Fintype.card V) :
    Approximates (Fintype.card V) C (rows G D) c (vertexCut G D solver c C) := by
  unfold Contract at h
  unfold vertexCut
  cases e : solver (vertexRows G D) c with
  | none =>
    rw [e] at h
    exact impossible (vertex_exact G D) hc h
  | some w =>
    rw [e] at h
    obtain ⟨_,f,p⟩ := (best_iff (vertex_exact G D) hc).mp (show Minimizes _ c w from h)
    refine ⟨⟨f,p⟩,fun r s hr hi hs hW => ?_⟩
    exact approximate (vertex_exact G D) hc h hr hs
      (vertex_main G C hn hc p.2.1 hr hi hs hW)
      (fun _ z => hit_of_cut (covers_iff.mp p.2.2.1) z)

theorem edgeCut_spec {solver : Optimizer E ↥D (V ⊕ E) K} {c : E → K}
    (h : Contract solver (edgeRows g D) c) (hc : ∀ i, 0 ≤ c i) (C : ℕ) (hn : 1 ≤ Fintype.card V) :
    Approximates (Fintype.card V) C (Edge.rows g D) c (edgeCut g D solver c C) := by
  unfold Contract at h
  unfold edgeCut
  cases e : solver (edgeRows g D) c with
  | none =>
    rw [e] at h
    exact impossible (edge_exact g D) hc h
  | some w =>
    rw [e] at h
    obtain ⟨_,f,p⟩ := (best_iff (edge_exact g D) hc).mp (show Minimizes _ c w from h)
    refine ⟨⟨f,p⟩,fun r s hr hi hs hW => ?_⟩
    exact approximate (edge_exact g D) hc h hr hs
      (edge_main g C hn hc p.2.1 hr hi hs hW)
      (fun _ z => Edge.hit_of_cut (Edge.covers_iff.mp p.2.2.1) z)
end Directed.Weighted
