import DirectedFlowCutGap.ClosedShortcutMatrix
import DirectedFlowCutGap.EdgeFactorWeakConnectivityCheck

/-! Generate labels from the undirected connectivity of the actual Boolean
graph. One closure supplies a representative for each vertex. -/
namespace DirectedFlowCutGap.AutomaticWeakLabels

open scoped BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open EdgeFactorWeakConnectivity (SameComponent symmetricGraph component_iff_path)
open EncodedShortcutReachability (Input)

private def symmetric {n : Nat} (A : Adjacency n) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => A[u.val][v.val] || A[v.val][u.val]

private theorem symmetric_eq {n : Nat} (A : Adjacency n) : graph (symmetric A) = symmetricGraph (graph A) := by
  ext u v
  change (symmetric A)[u.val][v.val] = true ↔ A[u.val][v.val] = true ∨ A[v.val][u.val] = true
  simp only [symmetric,Vector.getElem_ofFn,Bool.or_eq_true]

private def closureInput {n : Nat} (A : Adjacency n) : Input n :=
  ⟨symmetric A,Vector.replicate n true⟩

private def linked {n : Nat} (C : Adjacency n) (u v : Fin n) : Bool :=
  decide (u = v) || C[u.val][v.val]

private theorem linked_iff {n : Nat} (A : Adjacency n) (u v : Fin n) :
    linked (ClosedShortcutMatrix.run (closureInput A)).1 u v = true ↔ SameComponent (graph A) u v := by
  let D := closureInput A
  have all : D.removedSet = Finset.univ := by ext i; simp [D,closureInput,Input.mem_removedSet,Vector.getElem_replicate]
  have restricted : ShortcutReachability.restricted D.graph D.removedSet u v = symmetricGraph (graph A) := by
    ext s t
    have adapted : D.graph = symmetricGraph (graph A) := symmetric_eq A
    simp [ShortcutReachability.restricted,all,adapted]
  unfold linked
  change (decide (u = v) || (ClosedShortcutMatrix.run D).1[u.val][v.val]) = true ↔ _
  rw [ClosedShortcutMatrix.run_cell, Input.materialize_cell, Bool.or_eq_true, decide_eq_true_eq,
    Input.shortcut_true, restricted]
  rw [component_iff_path]
  by_cases same : u = v
  · subst v
    exact ⟨fun _ => (component_iff_path _ _ _).mp (.refl _), fun _ => Or.inl rfl⟩
  · simp [same]

private def seek {n : Nat} (C : Adjacency n) (u : Fin n) : List (Fin n) → Fin n × Nat
  | [] => (u,3)
  | v :: rest =>
    let checked := BinaryVectorAccess.readMatrix C u v
    if decide (u = v) || checked.1 then (v,checked.2+6)
    else
      let later := seek C u rest
      (later.1,checked.2+later.2+6)

private def seekBudget (n count : Nat) : Nat := count * (2*BinaryVectorAccess.budget n.size+6)+3

private theorem seek_spec {n : Nat} (C : Adjacency n) (u : Fin n) (candidates : List (Fin n)) :
    (seek C u candidates).1 = (candidates.find? (linked C u)).getD u ∧
      (seek C u candidates).2 ≤ seekBudget n candidates.length := by
  induction candidates with
  | nil => simp [seek,seekBudget]
  | cons v rest ih =>
    have paid := BinaryVectorAccess.readMatrix_paid C u v le_rfl le_rfl
    have exactCell := BinaryVectorAccess.readMatrix_value C u v
    have outcome : (decide (u = v) || (BinaryVectorAccess.readMatrix C u v).1) = linked C u v := by
      simp only [linked,exactCell]
    unfold seek
    dsimp only
    rw [outcome]
    cases h : linked C u v with
    | false =>
      simp only [List.find?_cons, h, Bool.false_eq_true, ite_false, ih.1, true_and]
      have continuation := ih.2
      simp only [List.length_cons,seekBudget,Nat.add_mul,Nat.one_mul] at continuation ⊢
      omega
    | true =>
      simp only [List.find?_cons, h, ite_true, Option.getD_some, true_and]
      simp only [List.length_cons,seekBudget,Nat.add_mul,Nat.one_mul]
      omega

def derive {n : Nat} (A : Adjacency n) : Vector (Fin n) n × Nat :=
  let closure := ClosedShortcutMatrix.run (closureInput A)
  let candidates := List.finRange n
  let found := Vector.ofFn fun u => seek closure.1 u candidates
  (found.map Prod.fst,closure.2+(∑ u : Fin n, found[u.val].2)+20*n*n+16*n+8)

def budget (n : Nat) : Nat := ClosedShortcutMatrix.budget n + n*seekBudget n n+20*n*n+16*n+8

theorem derive_paid {n : Nat} (A : Adjacency n) : (derive A).2 ≤ budget n := by
  let closure := ClosedShortcutMatrix.run (closureInput A)
  have paidClosure : closure.2 ≤ ClosedShortcutMatrix.budget n := ClosedShortcutMatrix.run_paid _
  have each (u : Fin n) : (seek closure.1 u (List.finRange n)).2 ≤ seekBudget n n := by
    simpa only [List.length_finRange] using (seek_spec closure.1 u (List.finRange n)).2
  have total : (∑ u : Fin n, (seek closure.1 u (List.finRange n)).2) ≤ n*seekBudget n n := by
    exact (Finset.sum_le_sum fun u _ => each u).trans_eq (by simp)
  unfold derive budget
  simp only [Vector.getElem_ofFn]
  change closure.2+(∑ u : Fin n, (seek closure.1 u (List.finRange n)).2)+20*n*n+16*n+8 ≤ _
  omega

private theorem representative {n : Nat} (A : Adjacency n) (u : Fin n) :
    (derive A).1[u.val] = ((List.finRange n).find? (linked (ClosedShortcutMatrix.run (closureInput A)).1 u)).getD u := by
  simp only [derive,Vector.getElem_map,Vector.getElem_ofFn,Fin.eta]
  exact (seek_spec _ u _).1

theorem label_eq_iff {n : Nat} (A : Adjacency n) (u v : Fin n) :
    (derive A).1[u.val] = (derive A).1[v.val] ↔ SameComponent (graph A) u v := by
  let C := (ClosedShortcutMatrix.run (closureInput A)).1
  have root (x : Fin n) : SameComponent (graph A) x (derive A).1[x.val] := by
    rw [representative]
    change SameComponent (graph A) x (((List.finRange n).find? (linked C x)).getD x)
    cases found : (List.finRange n).find? (linked C x) with
    | none => exact .refl _
    | some picked => exact (linked_iff A x picked).mp (List.find?_some found)
  constructor
  · intro same
    have target := root v
    rw [← same] at target
    exact .trans _ _ _ (root u) (.symm _ _ target)
  · intro connected
    have row : linked C u = linked C v := by
      funext w
      apply Bool.eq_iff_iff.mpr
      rw [linked_iff A u w, linked_iff A v w]
      exact ⟨fun target => .trans _ _ _ (.symm _ _ connected) target,
        fun target => .trans _ _ _ connected target⟩
    rw [representative,representative]
    change ((List.finRange n).find? (linked C u)).getD u = ((List.finRange n).find? (linked C v)).getD v
    rw [row]
    have self : ((List.finRange n).find? (linked C v)).isSome :=
      List.find?_isSome.mpr ⟨v,List.mem_finRange v,(linked_iff A v v).mpr (.refl _)⟩
    cases found : (List.finRange n).find? (linked C v) with
    | none => simp [found] at self
    | some picked => rfl

theorem adjacent {n : Nat} (A : Adjacency n) {s t : Fin n} (edge : (graph A).Adj s t) :
    (derive A).1[s.val] = (derive A).1[t.val] :=
  (label_eq_iff A s t).mpr (.rel _ _ edge)

end DirectedFlowCutGap.AutomaticWeakLabels
