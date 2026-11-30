import DirectedFlowCutGap.RationalZeroClasses

/-! Materialize the representative graph and least binary rational weight
for each bundle of original arcs. -/
namespace DirectedFlowCutGap.RationalZeroContraction

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open BinaryRational (Fraction)
open EdgeZeroContraction (Partition)

private abbrev Edge (n : ℕ) := Fin n × Fin n

private def arcs (n : ℕ) : List (Edge n) :=
  (List.finRange n).flatMap fun s => (List.finRange n).map fun t => (s,t)

private theorem always_mem {n : ℕ} (e : Edge n) : e ∈ arcs n :=
  List.mem_flatMap.mpr ⟨e.1,List.mem_finRange _,List.mem_map.mpr ⟨e.2,List.mem_finRange _,rfl⟩⟩

private def inBundle {n : ℕ} (A : Adjacency n) (labels : Vector (Fin n) n) (p e : Edge n) : Bool :=
  A[e.1.val][e.2.val] && decide ((labels[e.1.val],labels[e.2.val])=p)

private def raw {n : ℕ} (w : Weights n) (e : Edge n) : Fraction := w[e.1.val][e.2.val]

private noncomputable def interpret (q : Fraction) : ℝ≥0 :=
  ((BinaryRational.decode q).value : ℝ≥0)

private theorem raw_weight {n : ℕ} (w : Weights n) (e : Edge n) : interpret (raw w e)=weights w e := rfl

private theorem le_iff (a b : Fraction) : (BinaryRational.le a b).1=true ↔ interpret a ≤ interpret b := by
  rw [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true]
  exact NNRat.cast_le.symm

private def insertBest (q : Fraction) : Option Fraction → Option Fraction
  | none => some q
  | some current => some (if (BinaryRational.le q current).1 then q else current)

private def best {n : ℕ} (A : Adjacency n) (w : Weights n) (labels : Vector (Fin n) n) (p : Edge n) :
    List (Edge n) → Option Fraction
  | [] => none
  | e::tail =>
    let selected := best A w labels p tail
    if inBundle A labels p e then insertBest (raw w e) selected else selected

private def BestSpec {n : ℕ} (A : Adjacency n) (w : Weights n) (labels : Vector (Fin n) n) (p : Edge n)
    (xs : List (Edge n)) : Option Fraction → Prop
  | none => ∀ e ∈ xs, inBundle A labels p e=false
  | some q => (∃ e ∈ xs, inBundle A labels p e=true ∧ q=raw w e) ∧
      ∀ e ∈ xs, inBundle A labels p e=true → interpret q ≤ weights w e

private theorem best_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (labels : Vector (Fin n) n) (p : Edge n)
    (xs : List (Edge n)) : BestSpec A w labels p xs (best A w labels p xs) := by
  induction xs with
  | nil => simp [best,BestSpec]
  | cons e tail ih =>
    cases here : inBundle A labels p e
    · cases saved : best A w labels p tail with
      | none =>
        rw [saved] at ih
        simp only [best,here,Bool.false_eq_true,ite_false,saved,BestSpec]
        intro f hf
        rcases List.mem_cons.mp hf with rfl | later
        · exact here
        · exact ih f later
      | some q =>
        rw [saved] at ih
        simp only [best,here,Bool.false_eq_true,ite_false,saved,BestSpec]
        obtain ⟨⟨f,hf,included,value⟩,within⟩ := ih
        refine ⟨⟨f,List.mem_cons_of_mem _ hf,included,value⟩,?_⟩
        intro g hg listed
        rcases List.mem_cons.mp hg with rfl | rest
        · simp [here] at listed
        · exact within g rest listed
    · cases saved : best A w labels p tail with
      | none =>
        rw [saved] at ih
        simp only [best,here,ite_true,saved,insertBest,BestSpec]
        refine ⟨⟨e,List.mem_cons_self,here,rfl⟩,?_⟩
        intro f hf listed
        rcases List.mem_cons.mp hf with rfl | rest
        · exact (raw_weight w f).le
        · simp [ih f rest] at listed
      | some q =>
        rw [saved] at ih
        obtain ⟨⟨f,hf,included,value⟩,within⟩ := ih
        by_cases first : (BinaryRational.le (raw w e) q).1=true
        · simp only [best,here,ite_true,saved,insertBest,first,BestSpec]
          refine ⟨⟨e,List.mem_cons_self,here,rfl⟩,?_⟩
          intro g hg listed
          rcases List.mem_cons.mp hg with rfl | rest
          · exact (raw_weight w g).le
          · exact ((le_iff _ _).mp first).trans (within g rest listed)
        · simp only [best,here,ite_true,saved,insertBest,first,BestSpec]
          refine ⟨⟨f,List.mem_cons_of_mem _ hf,included,value⟩,?_⟩
          intro g hg listed
          rcases List.mem_cons.mp hg with rfl | rest
          · exact (le_of_not_ge (fun h => first ((le_iff _ _).mpr h))).trans_eq (raw_weight w g)
          · exact within g rest listed

structure Result (n : ℕ) where
  representatives : Vector (Fin n) n
  adjacency : Adjacency n
  weights : Weights n

def run {n : ℕ} (A : Adjacency n) (w : Weights n) : Result n :=
  let labels := RationalZeroClasses.representatives A w
  let positions := arcs n
  let table := Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n =>
    if s=t then none else best A w labels (s,t) positions
  ⟨labels,table.map fun row => row.map Option.isSome,table.map fun row => row.map (fun q => q.getD BinaryRational.zero)⟩

private theorem inBundle_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (p e : Edge n) :
    inBundle A (RationalZeroClasses.representatives A w) p e=true ↔
      e ∈ (RationalZeroClasses.partition A w).fiber p := by
  rw [Partition.mem_fiber]
  simp only [inBundle,Bool.and_eq_true,decide_eq_true_eq]
  exact Iff.rfl

theorem adjacency_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    graph (run A w).adjacency=(RationalZeroClasses.partition A w).graph := by
  ext s t
  let P := RationalZeroClasses.partition A w
  change (run A w).adjacency[s.val][t.val]=true ↔ s≠t ∧ (P.fiber (s,t)).Nonempty
  simp only [run,Vector.getElem_map,Vector.getElem_ofFn]
  by_cases same : s=t
  · simp [same]
  · rw [and_iff_right same]
    simp only [same,ite_false]
    let out := best A w (RationalZeroClasses.representatives A w) (s,t) (arcs n)
    have spec := best_spec A w (RationalZeroClasses.representatives A w) (s,t) (arcs n)
    change BestSpec _ _ _ _ _ out at spec
    change out.isSome=true ↔ _
    cases chosen : out with
    | none =>
      rw [chosen] at spec
      simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
      intro ⟨e,member⟩
      have h := spec e (always_mem e)
      rw [(inBundle_iff A w (s,t) e).mpr member] at h
      cases h
    | some q =>
      rw [chosen] at spec
      obtain ⟨⟨e,_,member,_⟩,_⟩ := spec
      simp only [Option.isSome_some,true_iff]
      exact ⟨e,(inBundle_iff A w (s,t) e).mp member⟩

theorem weight_value {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n)
    (arc : (RationalZeroClasses.partition A w).graph.Adj e.1 e.2) :
    weights (run A w).weights e=(RationalZeroClasses.partition A w).weight e := by
  rcases e with ⟨s,t⟩
  let P := RationalZeroClasses.partition A w
  have distinct : s≠t := arc.1
  let out := best A w (RationalZeroClasses.representatives A w) (s,t) (arcs n)
  have spec := best_spec A w (RationalZeroClasses.representatives A w) (s,t) (arcs n)
  change BestSpec _ _ _ _ _ out at spec
  cases chosen : out with
  | none =>
    rw [chosen] at spec
    obtain ⟨f,member⟩ := arc.2
    have h := spec f (always_mem f)
    rw [(inBundle_iff A w (s,t) f).mpr member] at h
    cases h
  | some q =>
    rw [chosen] at spec
    obtain ⟨⟨f,_,member,eq⟩,minimum⟩ := spec
    have stored : raw (run A w).weights (s,t)=q := by
      simp only [run,raw,Vector.getElem_map,Vector.getElem_ofFn,distinct,ite_false]
      change out.getD _=_
      rw [chosen]
      rfl
    rw [← raw_weight,stored]
    apply le_antisymm
    · obtain ⟨g,original,tag,price⟩ := P.exists_minimum arc
      rw [price]
      apply minimum g (always_mem g)
      exact (inBundle_iff A w (s,t) g).mpr ((P.mem_fiber g (s,t)).mpr ⟨original,tag⟩)
    · obtain ⟨actual,tag⟩ := (P.mem_fiber f (s,t)).mp ((inBundle_iff A w (s,t) f).mp member)
      rw [eq,raw_weight,← tag]
      exact P.weight_le_of_arc f actual

theorem total_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let Q := run A w
    let P := RationalZeroClasses.partition A w
    totalEdgeWeight (graph Q.adjacency) (weights Q.weights)=totalEdgeWeight P.graph P.weight := by
  dsimp only
  rw [adjacency_value]
  apply Finset.sum_congr rfl
  intro e found
  exact weight_value A w e ((mem_graphEdges _ _).mp found)

theorem total_le {n : ℕ} (A : Adjacency n) (w : Weights n) :
    let Q := run A w
    totalEdgeWeight (graph Q.adjacency) (weights Q.weights) ≤ totalEdgeWeight (graph A) (weights w) :=
  (total_value A w).trans_le (RationalZeroClasses.partition A w).total_le

theorem distance_value {n : ℕ} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    let Q := run A w
    edgeDistance (graph Q.adjacency) (weights Q.weights) (Q.representatives[s.val]) (Q.representatives[t.val]) =
      edgeDistance (graph A) (weights w) s t := by
  let P := RationalZeroClasses.partition A w
  change edgeDistance (graph (run A w).adjacency) (weights (run A w).weights) (P.representative s)
    (P.representative t) = _
  rw [adjacency_value]
  exact (edgeDistance_congr_on_edges P.graph _ _ (fun u v arc => weight_value A w (u,v) arc)).trans
    (P.distance_project s t)

def pullback {n : ℕ} (A : Adjacency n) (Q : Result n) (X : Finset (Edge n)) : Finset (Edge n) :=
  Finset.univ.filter fun e =>
    A[e.1.val][e.2.val]=true ∧ (Q.representatives[e.1.val],Q.representatives[e.2.val])∈X

theorem pullback_value {n : ℕ} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n)) :
    pullback A (run A w) X=(RationalZeroClasses.partition A w).pullback X := by
  ext e
  simp only [pullback,Finset.mem_univ,Finset.mem_filter,true_and,Partition.mem_pullback]
  exact Iff.rfl

theorem pullback_cut {n : ℕ} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n))
    (valid : IsIntegralEdgeCut (graph (run A w).adjacency) X
      (edgeThresholdDemands (graph (run A w).adjacency) (weights (run A w).weights))) :
    IsIntegralEdgeCut (graph A) (pullback A (run A w) X) (edgeThresholdDemands (graph A) (weights w)) := by
  let P := RationalZeroClasses.partition A w
  rw [pullback_value]
  apply P.pullback_cut X
  rw [adjacency_value] at valid
  intro s t demand
  apply valid s t
  have same := edgeDistance_congr_on_edges P.graph s t
    (fun u v arc => weight_value A w (u,v) arc)
  change 1 ≤ edgeDistance P.graph (weights (run A w).weights) s t
  rw [same]
  exact demand

theorem projected_weight_le {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n)
    (original : (graph A).Adj e.1 e.2) :
    let Q := run A w
    let p := (Q.representatives[e.1.val],Q.representatives[e.2.val])
    actualEdgeWeight (graph Q.adjacency) (weights Q.weights) p ≤ weights w e := by
  let Q := run A w
  let P := RationalZeroClasses.partition A w
  let p := P.project e
  change actualEdgeWeight (graph Q.adjacency) (weights Q.weights) p ≤ weights w e
  rw [adjacency_value]
  by_cases present : P.graph.Adj p.1 p.2
  · rw [actualEdgeWeight_of_adj _ _ present,weight_value A w p present]
    exact P.weight_le_of_arc e original
  · rw [actualEdgeWeight_of_not_adj _ _ present]
    exact zero_le

end DirectedFlowCutGap.RationalZeroContraction
