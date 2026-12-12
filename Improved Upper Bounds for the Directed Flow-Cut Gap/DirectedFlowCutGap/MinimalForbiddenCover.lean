import DirectedFlowCutGap.TwoProtectedForests

/-! The greedy output is inclusion-minimal. A rejected removal cannot
become possible after further arcs are deleted. -/
namespace DirectedFlowCutGap.MinimalForbiddenCover
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge)
open ProtectedForest (Goes widen)
open ForbiddenReach (keep Covers)
open ForbiddenReduction (step step_spec fold_spec reduce reduce_spec reaches_iff)

variable {n : ℕ}

theorem indispensable (A : Adjacency n) (B : Finset (Edge n)) (e : Edge n)
    (kept : e ∈ step A B e) :
    ¬ Goes (keep (graph A) (B.erase e)) e.1 e.2 := by
  intro yes
  have h := (step_spec A B e).1 kept
  have path := (reaches_iff A (B.erase e) e.1 e.2).mpr yes
  simp [step,h,path] at kept

theorem needed (A : Adjacency n) (B : Finset (Edge n)) (order : List (Edge n)) (e : Edge n)
    (tested : e ∈ order) (kept : e ∈ order.foldl (step A) B) :
    ¬ Goes (keep (graph A) ((order.foldl (step A) B).erase e)) e.1 e.2 := by
  induction order generalizing B with
  | nil => contradiction
  | cons f rest ih =>
    rcases List.mem_cons.mp tested with eq | later
    · subst f
      have sub := (fold_spec A (step A B e) rest).1
      have le := sub.trans (step_spec A B e).1
      intro path
      exact indispensable A B e (sub kept) (widen (Finset.erase_subset_erase _ le) path)
    · exact ih (step A B f) later kept

theorem minimal (A : Adjacency n) (B C : Finset (Edge n))
    (sub : C ⊆ reduce A B) (covers : Covers (graph A) (reduce A B) C) : reduce A B ⊆ C := by
  intro e he
  have actual := (Finset.mem_inter.mp ((reduce_spec A B).1 he)).2
  have path := covers e.1 e.2 ((mem_graphEdges ..).mp actual) he
  by_contra absent
  have essential := needed A (B ∩ RationalExactEdgeOracle.arcSet A)
    (RetainedTapeInput.allPairs n) e (RetainedTapeInput.mem_allPairs ..) he
  have included : C ⊆ (reduce A B).erase e := by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun eq => absent (eq ▸ hf),sub hf⟩
  exact essential (widen included path)

end DirectedFlowCutGap.MinimalForbiddenCover
