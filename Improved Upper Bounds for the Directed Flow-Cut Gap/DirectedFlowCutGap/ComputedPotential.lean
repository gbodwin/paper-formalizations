import DirectedFlowCutGap.PotentialBandDraw
import DirectedFlowCutGap.EdgeFactorReversal
import DirectedFlowCutGap.RetainedPathSearch

/-! Recover conservative vertex coordinates from retained undirected paths.
Every component selects its least vertex as origin. A final exact check
guards the result. -/
namespace DirectedFlowCutGap.ComputedPotential

open scoped BigOperators NNReal
open BinaryArithmetic
open BinaryFractionalWalkOracle (graph)
open RationalEdgeThresholds (Weights weights)
open PotentialBandCut (valid)
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated

variable {n : Nat}

def undirected (A : Vector (Vector Bool n) n) : Digraph (Fin n) :=
  ⟨fun u v => (A[u.val][v.val] || A[v.val][u.val]) = true⟩

private instance (A : Vector (Vector Bool n) n) : DecidableRel (undirected A).Adj :=
  fun u v => inferInstanceAs (Decidable ((A[u.val][v.val] || A[v.val][u.val]) = true))

private def path (A : Vector (Vector Bool n) n) (s t : Fin n) :
    RetainedPathSearch.Result (undirected A) s t :=
  RetainedPathSearch.search (ResidualSearch.Enumeration.fin n) (fun _ _ => (inferInstance,2)) s t

private def reachable (A : Vector (Vector Bool n) n) (s t : Fin n) : Bool :=
  match (path A s t).result with
  | .found _ => true
  | .stopped _ => false

private theorem reachable_iff (A : Vector (Vector Bool n) n) (s t : Fin n) :
    reachable A s t = true ↔ Nonempty (SimplePath (undirected A) s t) := by
  unfold reachable
  cases (path A s t).result with
  | found p => exact ⟨fun _ => ⟨p⟩,fun _ => rfl⟩
  | stopped noPath => exact ⟨fun h => by contradiction,fun present => (noPath present).elim⟩

private def roots (A : Vector (Vector Bool n) n) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun s => reachable A s t = true)

private theorem roots_nonempty (A : Vector (Vector Bool n) n) (t : Fin n) : (roots A t).Nonempty :=
  ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(reachable_iff A t t).mpr ⟨SimplePath.refl _ t⟩⟩⟩

private def origin (A : Vector (Vector Bool n) n) (t : Fin n) : Fin n :=
  (roots A t).min' (roots_nonempty A t)

private theorem origin_reached (A : Vector (Vector Bool n) n) (t : Fin n) :
    Nonempty (SimplePath (undirected A) (origin A t) t) := by
  apply (reachable_iff A _ t).mp
  exact (Finset.mem_filter.mp (Finset.min'_mem (roots A t) (roots_nonempty A t))).2

private theorem roots_of_adj {A : Vector (Vector Bool n) n} {u v : Fin n}
    (arc : (undirected A).Adj u v) : roots A u = roots A v := by
  by_cases same : u=v
  · rw [same]
  have reverse : (undirected A).Adj v u := by simpa only [undirected,Bool.or_comm] using arc
  ext r
  simp only [roots,Finset.mem_filter,Finset.mem_univ,true_and,reachable_iff]
  constructor
  · rintro ⟨p⟩
    obtain ⟨q,_⟩ := p.exists_composition (SimplePath.edge arc same)
    exact ⟨q⟩
  · rintro ⟨p⟩
    obtain ⟨q,_⟩ := p.exists_composition (SimplePath.edge reverse (Ne.symm same))
    exact ⟨q⟩

def signedStep (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat)
    (e : Fin n × Fin n) : Int :=
  if A[e.1.val][e.2.val] then size e else -(size e.swap : Int)

private theorem signedStep_eq {A : Vector (Vector Bool n) n} {size : Fin n × Fin n → Nat}
    (p : Fin n → Int)
    (certified : ∀ e ∈ graphEdges (graph A), (size e : Int) = p e.2-p e.1)
    {u v : Fin n} (arc : (undirected A).Adj u v) :
    signedStep A size (u,v) = p v-p u := by
  unfold signedStep
  by_cases present : A[u.val][v.val] = true
  · simp only [present,ite_true]
    exact certified (u,v) ((mem_graphEdges _ _).mpr present)
  · rw [ite_eq_right present]
    have reverse : A[v.val][u.val] = true := by
      change (A[u.val][v.val] || A[v.val][u.val]) = true at arc
      simpa [present] using arc
    have backward : (size (v,u) : Int) = p u-p v := certified (v,u) ((mem_graphEdges _ _).mpr reverse)
    change -(size (v,u) : Int) = _
    omega

private theorem sum_path (p : Fin n → Int) {A : Vector (Vector Bool n) n}
    {size : Fin n × Fin n → Nat}
    (certified : ∀ e ∈ graphEdges (graph A), (size e : Int) = p e.2-p e.1)
    {s t : Fin n} (q : SimplePath (undirected A) s t) :
    ((FlowTable.edgeList q).map (signedStep A size)).sum = p t-p s := by
  have telescope (k : Nat) (vs : Fin (k+1) → Fin n) :
      (∑ i : Fin k, (p (vs i.succ)-p (vs i.castSucc))) = p (vs (Fin.last k))-p (vs 0) := by
    induction k with
    | zero =>
      rw [Fin.sum_univ_zero]
      simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have pre := ih (fun v => vs v.castSucc)
      simp only [Fin.succ_castSucc,Fin.castSucc_zero] at pre ⊢
      rw [pre]
      have last : (Fin.last k).succ = Fin.last (k+1) := rfl
      rw [last]
      omega
  simp only [FlowTable.edgeList,List.map_ofFn,List.sum_ofFn]
  calc
    _ = ∑ i : Fin q.edgeLength, (p (q.vertex i.succ)-p (q.vertex i.castSucc)) :=
      Finset.sum_congr rfl fun i _ => signedStep_eq p certified (q.adjacent i)
    _ = p t-p s := by rw [telescope q.edgeLength q.vertex,q.source_eq,q.target_eq]

private def translation (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat)
    (t : Fin n) : Int :=
  (((path A (origin A t) t).edges).map (signedStep A size)).sum

private theorem translation_eq {A : Vector (Vector Bool n) n} {size : Fin n × Fin n → Nat}
    (p : Fin n → Int)
    (certified : ∀ e ∈ graphEdges (graph A), (size e : Int) = p e.2-p e.1) (t : Fin n) :
    translation A size t = p t-p (origin A t) := by
  unfold translation
  let r := path A (origin A t) t
  have correct := r.correct
  cases result : r.result with
  | stopped unreachable => exact (unreachable (origin_reached A t)).elim
  | found q =>
    change (r.edges.map (signedStep A size)).sum = _
    rw [result] at correct
    rw [correct]
    exact sum_path p certified q

def coordinates (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat) : Fin n → Nat :=
  let steps := Vector.ofFn (translation A size)
  let offset := ∑ v : Fin n, steps[v.val].natAbs
  fun t => ((offset : Int)+steps[t.val]).toNat

private theorem coordinates_cast (A : Vector (Vector Bool n) n) (size : Fin n × Fin n → Nat) (t : Fin n) :
    (coordinates A size t : Int) = ((∑ v : Fin n, (translation A size v).natAbs : Nat) : Int) +
      translation A size t := by
  have grows : (translation A size t).natAbs ≤ ∑ v : Fin n, (translation A size v).natAbs :=
    Finset.single_le_sum (f := fun v => (translation A size v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  simp only [coordinates,Vector.getElem_ofFn,Fin.eta]
  omega

theorem coordinates_preserve {A : Vector (Vector Bool n) n} {size : Fin n × Fin n → Nat}
    (p : Fin n → Int)
    (certified : ∀ e ∈ graphEdges (graph A), (size e : Int) = p e.2-p e.1)
    (e : Fin n × Fin n) (actual : e ∈ graphEdges (graph A)) :
    coordinates A size e.1 ≤ coordinates A size e.2 ∧
      coordinates A size e.2-coordinates A size e.1 = size e := by
  have present : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp actual
  have edge : (undirected A).Adj e.1 e.2 := by simp [undirected,present]
  have root : origin A e.1 = origin A e.2 := by
    unfold origin
    congr 1
    exact roots_of_adj edge
  have a := (coordinates_cast A size e.1).trans (by rw [translation_eq p certified e.1])
  have b := (coordinates_cast A size e.2).trans (by rw [translation_eq p certified e.2,← root])
  have delta : (size e : Int) = p e.2-p e.1 := certified e actual
  omega

/-- Work reported by the retained path searches used to obtain the row of
each signed translation. This excludes signed arithmetic and dense lookups. -/
def searchWork (A : Vector (Vector Bool n) n) : Nat :=
  ∑ t : Fin n, ((∑ r : Fin n, (path A r t).work)+(path A (origin A t) t).work)

theorem searchWork_paid (A : Vector (Vector Bool n) n) :
    searchWork A ≤ n*(n+1)*RetainedPathSearch.searchBound n 2 := by
  let budget := RetainedPathSearch.searchBound n 2
  have paid (r t : Fin n) : (path A r t).work ≤ budget := by
    unfold path
    simpa only [budget,Fintype.card_fin] using
      (RetainedPathSearch.search_bound (G:=undirected A) (ResidualSearch.Enumeration.fin n)
        (fun _ _ => (inferInstance,2)) 2 (fun _ _ => le_rfl) r t)
  calc
    searchWork A ≤ ∑ _ : Fin n, (n*budget+budget) := by
      apply Finset.sum_le_sum
      intro t _
      refine Nat.add_le_add ?_ (paid _ _)
      exact (Finset.sum_le_sum (fun r _ => paid r t)).trans_eq (by simp)
    _ = n*(n+1)*budget := by
      simp [Finset.sum_const,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]

end DirectedFlowCutGap.ComputedPotential
