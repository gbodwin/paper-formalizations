import DirectedFlowCutGap.EdgeZeroContraction
import DirectedFlowCutGap.RationalEdgeThresholds
import DirectedFlowCutGap.ClosedShortcutMatrix

/-! Evaluate representatives on binary rational weights. The closed
reachability table is shared by all classes. -/
namespace DirectedFlowCutGap.RationalZeroClasses

open scoped NNReal NNRat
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

end DirectedFlowCutGap.RationalZeroClasses
