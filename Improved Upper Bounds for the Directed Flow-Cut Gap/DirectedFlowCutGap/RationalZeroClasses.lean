import DirectedFlowCutGap.EdgeZeroContraction
import DirectedFlowCutGap.RationalEdgeThresholds
import DirectedFlowCutGap.ClosedShortcutMatrix

/-! Evaluate representatives on binary rational weights. The closed
reachability table is shared by all classes. -/
namespace DirectedFlowCutGap.RationalZeroClasses

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph decodeCost)
open RationalEdgeThresholds (Weights weights cost)
open EncodedShortcutReachability (Input)
open EdgeZeroContraction (Partition canonical canonical_same_iff)

private def zeroGraph {n : ℕ} (A : Adjacency n) (w : Weights n) : Input n :=
  { adjacency := Vector.ofFn fun s => Vector.ofFn fun t =>
      A[s.val][t.val] && (BinaryArithmetic.isZero w[s.val][t.val].num).1
    removed := Vector.replicate n true }

private theorem zero_arc {n : ℕ} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    (zeroGraph A w).graph.Adj s t ↔ (graph A).Adj s t ∧ weights w (s,t)=0 := by
  change (zeroGraph A w).adjacency[s.val][t.val]=true ↔ _
  simp only [zeroGraph,Vector.getElem_ofFn,Bool.and_eq_true,(BinaryArithmetic.isZero_spec _).1]
  apply and_congr_right
  intro _
  change BinaryArithmetic.value w[s.val][t.val].num=0 ↔
    (((BinaryRational.decode w[s.val][t.val]).value : ℝ≥0)=0)
  rw [← NNRat.cast_zero (α := ℝ≥0),NNRat.cast_inj,RawNonnegativeRational.Code.value_eq_zero]
  rfl

private theorem walk_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    Nonempty (DirectedWalk (zeroGraph A w).graph s t) ↔
      ∃ p : DirectedWalk (graph A) s t, p.edgeWeight (weights w)=0 := by
  constructor
  · rintro ⟨path⟩
    induction path with
    | refl s => exact ⟨.refl s,rfl⟩
    | @cons s u t arc tail ih =>
      obtain ⟨use,zero⟩ := (zero_arc A w s u).mp arc
      obtain ⟨path,rest⟩ := ih
      exact ⟨.cons use path,by simp only [DirectedWalk.edgeWeight,zero,rest,add_zero]⟩
  · rintro ⟨path,zero⟩
    induction path with
    | refl s => exact ⟨.refl s⟩
    | @cons s u t arc tail ih =>
      have sum : weights w (s,u)+tail.edgeWeight (weights w)=0 := zero
      have left : weights w (s,u)=0 := le_antisymm ((le_add_right le_rfl).trans_eq sum) zero_le
      have right : tail.edgeWeight (weights w)=0 := le_antisymm ((le_add_left le_rfl).trans_eq sum) zero_le
      obtain ⟨rest⟩ := ih right
      exact ⟨.cons ((zero_arc A w s u).mpr ⟨arc,left⟩) rest⟩

private def reachable {n : ℕ} (table : Adjacency n) (s t : Fin n) : Bool :=
  decide (s=t) || table[s.val][t.val]

private theorem reachable_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    reachable (ClosedShortcutMatrix.run (zeroGraph A w)).1 s t=true ↔
      ∃ p : DirectedWalk (graph A) s t, p.edgeWeight (weights w)=0 := by
  let D := zeroGraph A w
  by_cases same : s=t
  · subst t
    simp only [reachable,decide_true,Bool.true_or,true_iff]
    exact ⟨.refl _,rfl⟩
  · have removed : D.removedSet=Finset.univ := by
      ext u
      simp only [D,Input.mem_removedSet,zeroGraph,Vector.getElem_replicate,Finset.mem_univ]
    have restricted : ShortcutReachability.restricted D.graph D.removedSet s t=D.graph := by
      ext x y
      simp [ShortcutReachability.restricted,removed]
    unfold reachable
    simp only [same,decide_false,Bool.false_or,ClosedShortcutMatrix.run_cell,Input.materialize_cell,Input.shortcut_true]
    change (s≠t ∧ Nonempty (SimplePath (ShortcutReachability.restricted D.graph D.removedSet s t) s t)) ↔ _
    rw [restricted]
    exact (and_iff_right same).trans (nonempty_simplePath_iff_directedWalk.trans (walk_iff A w s t))

private def inSameClass {n : ℕ} (table : Adjacency n) (s t : Fin n) : Bool :=
  reachable table s t && reachable table t s

private theorem inSameClass_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    inSameClass (ClosedShortcutMatrix.run (zeroGraph A w)).1 s t=true ↔
      (canonical (graph A) (weights w)).representative s=(canonical (graph A) (weights w)).representative t := by
  simp only [inSameClass,Bool.and_eq_true,reachable_iff]
  exact (canonical_same_iff _ _ _ _).symm

private def firstClass {n : ℕ} (table : Adjacency n) (s : Fin n) : Option (Fin n) :=
  (List.finRange n).find? (inSameClass table s)

def representatives {n : ℕ} (A : Adjacency n) (w : Weights n) : Vector (Fin n) n :=
  let table := (ClosedShortcutMatrix.run (zeroGraph A w)).1
  Vector.ofFn fun s => (firstClass table s).getD s

theorem representative_same_class {n : ℕ} (A : Adjacency n) (w : Weights n) (s : Fin n) :
    (canonical (graph A) (weights w)).representative (representatives A w)[s.val]=
      (canonical (graph A) (weights w)).representative s := by
  let table := (ClosedShortcutMatrix.run (zeroGraph A w)).1
  simp only [representatives,Vector.getElem_ofFn]
  change (canonical (graph A) (weights w)).representative ((firstClass table s).getD s)=_
  cases found : firstClass table s with
  | none => rfl
  | some t =>
    exact ((inSameClass_iff A w s t).mp (List.find?_some found)).symm

theorem representatives_eq_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    (representatives A w)[s.val]=(representatives A w)[t.val] ↔
      (canonical (graph A) (weights w)).representative s=(canonical (graph A) (weights w)).representative t := by
  let table := (ClosedShortcutMatrix.run (zeroGraph A w)).1
  constructor
  · intro eq
    rw [← representative_same_class A w s,← representative_same_class A w t,eq]
  · intro eq
    have first : firstClass table s=firstClass table t := by
      apply List.find?_congr
      intro q _
      apply Bool.eq_iff_iff.mpr
      rw [inSameClass_iff A w s q,inSameClass_iff A w t q,eq]
    have some : ∃ q, firstClass table s=Option.some q := by
      cases found : firstClass table s with
      | none =>
        exfalso
        apply (List.find?_eq_none.mp found) s (List.mem_finRange _)
        exact (inSameClass_iff A w s s).mpr rfl
      | some q => exact ⟨q,rfl⟩
    obtain ⟨q,found⟩ := some
    simp only [representatives,Vector.getElem_ofFn]
    change (firstClass table s).getD s=(firstClass table t).getD t
    rw [← first,found]
    rfl

def partition {n : ℕ} (A : Adjacency n) (w : Weights n) : Partition (graph A) (weights w) where
  representative s := (representatives A w)[s.val]
  zeroWalk s t equal := (canonical (graph A) (weights w)).zeroWalk s t
    ((representatives_eq_iff A w s t).mp equal)

/-- Remove a positive arc when its endpoints already have a directed
zero-length walk. Compute and share the existing zero-closure table. -/
def pruneBypass {n : Nat} (A : Adjacency n) (w : Weights n) : Adjacency n :=
  let D := zeroGraph A w
  let table := (ClosedShortcutMatrix.run D).1
  Vector.ofFn fun s => Vector.ofFn fun t =>
    A[s.val][t.val] && (D.adjacency[s.val][t.val] || !(reachable table s t))

theorem pruneBypass_adj {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    (graph (pruneBypass A w)).Adj s t ↔
      (graph A).Adj s t ∧
        (weights w (s,t) = 0 ∨ ¬ ∃ p : DirectedWalk (graph A) s t, p.edgeWeight (weights w) = 0) := by
  change (pruneBypass A w)[s.val][t.val] = true ↔ _
  simp only [pruneBypass,Vector.getElem_ofFn,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  change (graph A).Adj s t ∧ ((zeroGraph A w).graph.Adj s t ∨
    reachable (ClosedShortcutMatrix.run (zeroGraph A w)).1 s t = false) ↔ _
  rw [zero_arc,← Bool.not_eq_true,reachable_iff]
  tauto

private theorem lift_zero_walk {V : Type*} {G H : Digraph V} (w : V × V → ℝ≥0)
    (lift : ∀ ⦃a b⦄, G.Adj a b → w (a,b) = 0 → H.Adj a b)
    {s t : V} (p : DirectedWalk G s t) (zero : p.edgeWeight w = 0) :
    ∃ q : DirectedWalk H s t, q.edgeWeight w = 0 := by
  induction p with
  | refl s => exact ⟨.refl s,rfl⟩
  | @cons a b t h p ih =>
    have sum : w (a,b) + p.edgeWeight w = 0 := zero
    have first : w (a,b) = 0 := le_antisymm ((le_add_right le_rfl).trans_eq sum) zero_le
    have last : p.edgeWeight w = 0 := le_antisymm ((le_add_left le_rfl).trans_eq sum) zero_le
    obtain ⟨q,weight⟩ := ih last
    exact ⟨.cons (lift h first) q,by simp only [DirectedWalk.edgeWeight,first,weight,add_zero]⟩

private theorem replace_walk {V : Type*} {G H : Digraph V} (w : V × V → ℝ≥0)
    (step : ∀ ⦃a b⦄, G.Adj a b → ∃ q : DirectedWalk H a b, q.edgeWeight w ≤ w (a,b))
    {s t : V} (p : DirectedWalk G s t) :
    ∃ q : DirectedWalk H s t, q.edgeWeight w ≤ p.edgeWeight w := by
  induction p with
  | refl s => exact ⟨.refl s,le_rfl⟩
  | cons h p ih =>
    obtain ⟨first,firstWeight⟩ := step h
    obtain ⟨rest,restWeight⟩ := ih
    exact ⟨first.append rest,by
      rw [DirectedWalk.append_edgeWeight,DirectedWalk.edgeWeight]
      exact add_le_add firstWeight restWeight⟩

private theorem bypass_step {n : Nat} (A : Adjacency n) (w : Weights n) {s t : Fin n}
    (adjacent : (graph A).Adj s t) (missing : ¬ (graph (pruneBypass A w)).Adj s t) :
    ∃ p : DirectedWalk (graph A) s t, p.edgeWeight (weights w) = 0 := by
  by_contra none
  exact missing ((pruneBypass_adj A w s t).mpr ⟨adjacent,Or.inr none⟩)

theorem pruneBypass_distance {n : Nat} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    edgeDistance (graph (pruneBypass A w)) (weights w) s t =
      edgeDistance (graph A) (weights w) s t := by
  let H := graph (pruneBypass A w)
  let W := weights w
  apply le_antisymm
  · apply (le_edgeDistance_iff_all_walks (graph A) W s t _).mpr
    intro p
    have step {a b : Fin n} (arc : (graph A).Adj a b) :
        ∃ q : DirectedWalk H a b, q.edgeWeight W ≤ W (a,b) := by
      by_cases present : H.Adj a b
      · exact ⟨.cons present (.refl b),by simp [DirectedWalk.edgeWeight]⟩
      · obtain ⟨z,zero⟩ := bypass_step A w arc present
        have retained {u v : Fin n} (actual : (graph A).Adj u v) (free : W (u,v) = 0) :
            H.Adj u v := (pruneBypass_adj A w u v).mpr ⟨actual,Or.inl free⟩
        obtain ⟨q,weight⟩ := lift_zero_walk (G := graph A) (H := H) W (fun {u v} h free => retained (u := u) (v := v) h free) z zero
        exact ⟨q,weight.le.trans zero_le⟩
    obtain ⟨q,bound⟩ := replace_walk (G := graph A) (H := H) W (fun {a b} h => step (a := a) (b := b) h) p
    exact (edgeDistance_le_walk_weight W q).trans (ENNReal.coe_le_coe.mpr bound)
  · apply (le_edgeDistance_iff H W s t _).mpr
    intro p
    let lifted := p.changeGraph fun i =>
      ((pruneBypass_adj A w _ _).mp (p.adjacent i)).1
    exact edgeDistance_le_weight W lifted

/-- The zero walks substituted for discarded arcs remain available
after deleting a cut whose arcs all have positive length. -/
theorem pruneBypass_cut {n : Nat} (A : Adjacency n) (w : Weights n)
    (X : Finset (Fin n × Fin n)) (positive : ∀ e ∈ X, 0 < weights w e) (s t : Fin n) :
    EdgeCutsPair (graph (pruneBypass A w)) X s t ↔ EdgeCutsPair (graph A) X s t := by
  rw [edgeCutsPair_iff_no_deleted_walk,edgeCutsPair_iff_no_deleted_walk]
  constructor
  · intro cut ⟨p⟩
    have step {a b : Fin n} (arc : (edgeDeletedGraph (graph A) X).Adj a b) :
        ∃ q : DirectedWalk (edgeDeletedGraph (graph (pruneBypass A w)) X) a b,
          q.edgeWeight (weights w) ≤ weights w (a,b) := by
      by_cases present : (graph (pruneBypass A w)).Adj a b
      · exact ⟨.cons ⟨present,arc.2⟩ (.refl b),by simp [DirectedWalk.edgeWeight]⟩
      · obtain ⟨z,zero⟩ := bypass_step A w arc.1 present
        have retained {u v : Fin n} (actual : (graph A).Adj u v) (free : weights w (u,v) = 0) :
            (edgeDeletedGraph (graph (pruneBypass A w)) X).Adj u v := by
          refine ⟨(pruneBypass_adj A w u v).mpr ⟨actual,Or.inl free⟩,?_⟩
          intro inCut
          exact (ne_of_gt (positive (u,v) inCut)) free
        obtain ⟨q,weight⟩ := lift_zero_walk (G := graph A) (H := edgeDeletedGraph (graph (pruneBypass A w)) X)
          (weights w) (fun {u v} h free => retained (u := u) (v := v) h free) z zero
        exact ⟨q,weight.le.trans zero_le⟩
    obtain ⟨q,_⟩ := replace_walk (G := edgeDeletedGraph (graph A) X)
      (H := edgeDeletedGraph (graph (pruneBypass A w)) X) (weights w) (fun {a b} h => step (a := a) (b := b) h) p
    exact cut ⟨q⟩
  · intro cut ⟨p⟩
    have keep (a b : Fin n) (h : (edgeDeletedGraph (graph (pruneBypass A w)) X).Adj a b) :
        (edgeDeletedGraph (graph A) X).Adj a b :=
      ⟨((pruneBypass_adj A w a b).mp h.1).1,h.2⟩
    exact cut ⟨p.changeGraph keep⟩

end DirectedFlowCutGap.RationalZeroClasses
