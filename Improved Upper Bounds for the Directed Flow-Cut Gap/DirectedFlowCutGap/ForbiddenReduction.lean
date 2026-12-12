import DirectedFlowCutGap.ProtectedPriceMass
import DirectedFlowCutGap.ClosedShortcutMatrix

/-! Greedy transitive reduction on a specified support. Never discard an
arc until its endpoints are connected using only other retained arcs. -/
namespace DirectedFlowCutGap.ForbiddenReduction
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open ForbiddenReach (Covers keep)
open EncodedShortcutReachability (Input)
variable {n : ℕ}

def input (A : Adjacency n) (C : Finset (Edge n)) : Input n where
  adjacency := Vector.ofFn fun s => Vector.ofFn fun t =>
    A[s.val][t.val] && decide ((s,t) ∈ C)
  removed := Vector.replicate n true

theorem input_eq (A : Adjacency n) (C : Finset (Edge n)) :
    (input A C).graph = keep (graph A) C := by
  ext u v
  change (input A C).adjacency[u.val][v.val] = true ↔ A[u.val][v.val] = true ∧ (u,v) ∈ C
  simp [input]

def reaches (A : Adjacency n) (C : Finset (Edge n)) (e : Edge n) : Bool :=
  decide (e.1 = e.2) || (ClosedShortcutMatrix.run (input A C)).1[e.1.val][e.2.val]

theorem reaches_iff (A : Adjacency n) (C : Finset (Edge n)) (s t : Fin n) :
    reaches A C (s,t) = true ↔ Nonempty (DirectedWalk (keep (graph A) C) s t) := by
  rw [← input_eq]
  let D := input A C
  by_cases same : s = t
  · subst t
    simp only [reaches,decide_true,Bool.true_or,true_iff]
    exact ⟨.refl _⟩
  · have all : D.removedSet = Finset.univ := by
      ext u
      simp only [D,Input.mem_removedSet,input,Vector.getElem_replicate,Finset.mem_univ]
    have full : ShortcutReachability.restricted D.graph D.removedSet s t = D.graph := by
      ext x y
      simp [ShortcutReachability.restricted,all]
    simp only [reaches,same,decide_false,Bool.false_or,ClosedShortcutMatrix.run_cell,
      Input.materialize_cell,Input.shortcut_true]
    change (s ≠ t ∧ Nonempty (SimplePath (ShortcutReachability.restricted D.graph D.removedSet s t) s t)) ↔ _
    rw [full]
    exact (and_iff_right same).trans nonempty_simplePath_iff_directedWalk

def step (A : Adjacency n) (C : Finset (Edge n)) (e : Edge n) :=
  if e ∈ C then
    let smaller := C.erase e
    if reaches A smaller e then smaller else C
  else C

theorem step_spec (A : Adjacency n) (C : Finset (Edge n)) (e : Edge n) :
    step A C e ⊆ C ∧ Covers (graph A) C (step A C e) := by
  rw [step]
  split
  · dsimp only
    split
    · rename_i connects
      refine ⟨Finset.erase_subset ..,?_⟩
      intro s t arc h
      by_cases eq : (s,t) = e
      · subst e
        exact (reaches_iff A _ s t).mp connects
      · exact ⟨.cons ⟨arc,Finset.mem_erase.mpr ⟨eq,h⟩⟩ (.refl _)⟩
    · exact ⟨Finset.Subset.refl _,ForbiddenReach.self (graph A) C⟩
  · exact ⟨Finset.Subset.refl _,ForbiddenReach.self (graph A) C⟩

theorem fold_spec (A : Adjacency n) (C : Finset (Edge n)) (order : List (Edge n)) :
    order.foldl (step A) C ⊆ C ∧ Covers (graph A) C (order.foldl (step A) C) := by
  induction order generalizing C with
  | nil => exact ⟨Finset.Subset.refl _,ForbiddenReach.self (graph A) C⟩
  | cons e rest ih =>
    obtain ⟨sub,cover⟩ := step_spec A C e
    obtain ⟨sub',cover'⟩ := ih (step A C e)
    exact ⟨sub'.trans sub,ForbiddenReach.trans cover cover'⟩

def reduce (A : Adjacency n) (B : Finset (Edge n)) :=
  (RetainedTapeInput.allPairs n).foldl (step A) (B ∩ arcSet A)

theorem reduce_spec (A : Adjacency n) (B : Finset (Edge n)) :
    reduce A B ⊆ B ∩ graphEdges (graph A) ∧ Covers (graph A) B (reduce A B) := by
  rw [reduce,arcSet_value]
  obtain ⟨sub,cover⟩ := fold_spec A (B ∩ graphEdges (graph A)) (RetainedTapeInput.allPairs n)
  exact ⟨sub,fun s t adj he => cover s t adj
    (Finset.mem_inter.mpr ⟨he,(mem_graphEdges _ _).mpr adj⟩)⟩

end DirectedFlowCutGap.ForbiddenReduction
