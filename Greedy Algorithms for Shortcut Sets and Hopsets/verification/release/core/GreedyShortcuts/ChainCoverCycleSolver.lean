import GreedyShortcuts.ChainCoverResidualCycle
import GreedyShortcuts.ChainCoverFlowPriceInput

/-! Exact cycle cancellation on the literal split request. The objective
is the negative marked-vertex count, so each strict cancellation consumes
at least one of the original compact vertices' worth of remaining cost. -/
namespace GreedyShortcuts.ChainCoverFlow.PriceInput

open DirectedPaths CanonicalSegments SimpleGraph Finset FiniteDifferenceConstraints
open LinearDistancePreservers.ConsistentTiebreaking
open FlowPriceTransport

variable {n : ℕ}

private def bypassFlow (G : Fin n → Fin n → Prop) (k : ℕ) : Flow G k k where
  amount x y := if x = .source ∧ y = .sink then k else 0
  bounded x y := by
    by_cases h : x = .source ∧ y = .sink
    · obtain ⟨rfl,rfl⟩ := h
      classical
      simp [capacity,edge,markInput,markOutput,Vertex.entry,Vertex.mark,Vertex.exit]
    · simp [h]
  balance x := by
    by_cases hs : x = .source <;> by_cases ht : x = .sink <;> simp [hs,ht]

private def splitAmounts {G : Fin n → Fin n → Prop} {cap value : ℕ}
    (f : Flow G cap value) (edges : List (Fin n × Fin n)) : List ℕ :=
  (arcs cap (List.finRange n) edges).map fun a => f.amount a.tail a.head

private def cancelPacked (k : ℕ) (edges : List (Fin n × Fin n)) (values : List ℕ)
    {z : Fin (4*n+2)} (cycle : DWalk z z) : List ℕ :=
  (arcs k (List.finRange n) edges).zipWith (fun a (amount : ℕ) =>
    let u := compactIndex n a.tail
    let v := compactIndex n a.head
    ((amount : ℤ)+((ChainCoverFlow.traverse cycle u v : ℤ)-ChainCoverFlow.traverse cycle v u)).toNat)
    values

/-- The solver's output, with the number of residual audits and
arc visits in their relaxation scans. -/
structure CycleSolution (n : ℕ) where
  prices : Vector ℤ (4*n+2)
  amounts : List ℕ
  audits : ℕ
  arcVisits : ℕ

private def optimizeCycleLoop (k : ℕ) (edges : List (Fin n × Fin n)) (fuel : ℕ) (values : List ℕ)
    (audits visits : ℕ) : Option (CycleSolution n) :=
  let residual := residualArcs k edges values
  let visits := visits + (4*n+2)*residual.length
  match Sweep.residualAudit residual with
  | none => none
  | some (.inl prices) => some ⟨prices,values,audits+1,visits⟩
  | some (.inr ⟨_,cycle⟩) =>
    match fuel with
    | 0 => none
    | fuel+1 => optimizeCycleLoop k edges fuel (cancelPacked k edges values cycle) (audits+1) visits

/-- Start with all units on the direct source-to-sink row. Return the
packed prices and amounts of an optimum. -/
def solveSplitByCycles (k : ℕ) (edges : List (Fin n × Fin n)) : Option (CycleSolution n) :=
  let values := (arcs k (List.finRange n) edges).map fun a =>
    if a.tail = .source ∧ a.head = .sink then k else 0
  optimizeCycleLoop k edges n values 0 0

private theorem traverse_map_equiv {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (index : U ≃ V) {s t : U} (p : DWalk s t) (u v : U) :
    ChainCoverFlow.traverse (p.map (DirectedMap.hom index index.injective)) (index u) (index v) =
      ChainCoverFlow.traverse p u v := by
  induction p with
  | nil => rfl
  | @cons a b t ed p ih =>
    change (if index u = index a ∧ index v = index b then 1 else 0) +
      ChainCoverFlow.traverse (p.map (DirectedMap.hom index index.injective)) (index u) (index v) =
      (if u = a ∧ v = b then 1 else 0) + ChainCoverFlow.traverse p u v
    simp only [Equiv.apply_eq_iff_eq,ih]

private theorem weight_map_equiv {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (index : U ≃ V) (c : V → V → ℤ) {s t : U} (p : DWalk s t) :
    weight c (p.map (DirectedMap.hom index index.injective)) = weight (fun u v => c (index u) (index v)) p := by
  induction p with
  | nil => rfl
  | @cons a b t ed p ih =>
    change c (index a) (index b) + weight c (p.map (DirectedMap.hom index index.injective)) =
      c (index a) (index b) + weight (fun u v => c (index u) (index v)) p
    rw [ih]

private theorem cancelPacked_eq {G : Fin n → Fin n → Prop} {k : ℕ} (hG : Acyclic G)
    (f : Flow G k k) (edges : List (Fin n × Fin n))
    (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v)
    {z : Fin (4*n+2)} (cycle : DWalk z z)
    (hq : Allowed f.residual (cycle.map (DirectedMap.hom (splitEquiv n).symm (splitEquiv n).symm.injective)))
    (hc : ∀ u v, ChainCoverFlow.traverse
      (cycle.map (DirectedMap.hom (splitEquiv n).symm (splitEquiv n).symm.injective)) u v ≤ 1) :
    cancelPacked k edges (splitAmounts f edges) cycle =
      splitAmounts (f.cancelCycle hG _ hq hc) edges := by
  unfold cancelPacked splitAmounts
  rw [List.zipWith_map_right,List.zipWith_self]
  apply List.map_congr_left
  intro a ha
  have he := ((arcs_spec G k _ edges List.mem_finRange hE a).mp ha).1
  rw [f.cancelCycle_amount hG _ hq hc he]
  let index := splitEquiv n
  have ht (u v : Vertex (Fin n)) : ChainCoverFlow.traverse
      (cycle.map (DirectedMap.hom index.symm index.symm.injective)) u v =
        ChainCoverFlow.traverse cycle (index u) (index v) := by
    simpa only [Equiv.symm_apply_apply] using traverse_map_equiv index.symm cycle (index u) (index v)
  change ((f.amount a.tail a.head : ℤ)+((ChainCoverFlow.traverse cycle (index a.tail) (index a.head) : ℤ)-
    ChainCoverFlow.traverse cycle (index a.head) (index a.tail))).toNat = _
  rw [ht,ht]

private theorem checkedVector {G : Fin n → Fin n → Prop} {k : ℕ} (hG : Acyclic G)
    (f : Flow G k k) (edges : List (Fin n × Fin n)) (hnd : edges.Nodup)
    (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) (prices : Vector ℤ (4*n+2))
    (hP : ∀ x y, f.residual x y → prices[(compactIndex n y).val] ≤
      prices[(compactIndex n x).val]+Flow.residualPrice G x y) :
    SparseCertificate.checkPacked k k prices edges (splitAmounts f edges) = true := by
  let π (x : Vertex (Fin n)) := prices[(compactIndex n x).val]
  have hcert := f.priceCertificate_of_residual_constraints hG π hP
  have h := SparseCertificate.checkPacked_complete f π hcert edges hnd hE
  have he : SparseCertificate.packedPrices π = prices := by
    apply Vector.ext
    intro i hi
    rw [SparseCertificate.read_packedPrices π ⟨i,hi⟩]
    let index := splitEquiv n
    change prices[(index (index.symm ⟨i,hi⟩)).val] = prices[i]
    simp only [Equiv.apply_symm_apply]
  rwa [he] at h

private theorem cycleProgress {G : Fin n → Fin n → Prop} {k : ℕ} (hG : Acyclic G)
    (f : Flow G k k) (edges : List (Fin n × Fin n)) (hnd : edges.Nodup)
    (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    match Sweep.residualAudit (residualArcs k edges (splitAmounts f edges)) with
    | none => False
    | some (.inl prices) => SparseCertificate.checkPacked k k prices edges (splitAmounts f edges) = true
    | some (.inr ⟨_,cycle⟩) => ∃ g : Flow G k k, f.marked.card < g.marked.card ∧
        cancelPacked k edges (splitAmounts f edges) cycle = splitAmounts g edges := by
  let index := splitEquiv n
  let R (u v) := f.residual (index.symm u) (index.symm v)
  let cost (u v) := Flow.residualPrice G (index.symm u) (index.symm v)
  let residual := residualArcs k edges (splitAmounts f edges)
  have hrows (u v : Fin (4*n+2)) (c : ℤ) :
      (⟨u,v,c⟩ : Sweep.Arc (4*n+2)) ∈ residual ↔ R u v ∧ c = cost u v := by
    have h := mem_residualArcs_iff hG f edges hE (index.symm u) (index.symm v) c
    change (⟨index (index.symm u),index (index.symm v),c⟩ : Sweep.Arc _) ∈ residual ↔ _ at h
    simpa only [Equiv.apply_symm_apply] using h
  have ha := Sweep.residualAudit_spec R cost residual hrows
    (fun v => f.residual_irreflexive hG (index.symm v))
  change match Sweep.residualAudit residual with
    | none => _
    | some (.inl prices) => _
    | some (.inr ⟨_,cycle⟩) => _
  cases audit : Sweep.residualAudit residual with
  | none => simp only [audit] at ha
  | some result =>
    cases result with
    | inl prices =>
      simp only [audit] at ha
      apply checkedVector hG f edges hnd hE prices
      intro x y hxy
      have h := ha (index x) (index y) (by simpa only [R,Equiv.symm_apply_apply] using hxy)
      change prices[(index y).val] ≤ prices[(index x).val] + Flow.residualPrice G x y
      simpa only [cost,Equiv.symm_apply_apply] using h
    | inr cycleData =>
      obtain ⟨z,cycle⟩ := cycleData
      simp only [audit] at ha
      obtain ⟨hpath,_hlen,hcount,hweight⟩ := ha
      let walk := cycle.map (DirectedMap.hom index.symm index.symm.injective)
      have hp : Allowed f.residual walk :=
        DirectedMap.allowed_map index.symm index.symm.injective (fun _ _ h => h) cycle hpath
      have hc (u v : Vertex (Fin n)) : ChainCoverFlow.traverse walk u v ≤ 1 := by
        have he := traverse_map_equiv index.symm cycle (index u) (index v)
        simp only [Equiv.symm_apply_apply] at he
        rw [show ChainCoverFlow.traverse walk u v = _ from he]
        exact hcount _ _
      let g := f.cancelCycle hG walk hp hc
      have hcost : g.totalCost = f.totalCost+weight cost cycle := by
        rw [f.cancelCycle_totalCost hG walk hp hc,weight_map_equiv]
      have hmarks : f.marked.card < g.marked.card := by
        rw [g.totalCost_eq_neg_marked,f.totalCost_eq_neg_marked] at hcost
        omega
      exact ⟨g,hmarks,cancelPacked_eq hG f edges hE cycle hp hc⟩

private theorem optimizeCycleLoop_spec {G : Fin n → Fin n → Prop} {k : ℕ} (hG : Acyclic G)
    (edges : List (Fin n × Fin n)) (hnd : edges.Nodup) (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v)
    (fuel audits visits : ℕ) (f : Flow G k k) (hbudget : n ≤ f.marked.card+fuel) :
    ∃ result, optimizeCycleLoop k edges fuel (splitAmounts f edges) audits visits = some result ∧
      SparseCertificate.checkPacked k k result.prices edges result.amounts = true := by
  induction fuel generalizing f audits visits with
  | zero =>
    have h := cycleProgress hG f edges hnd hE
    cases audit : Sweep.residualAudit (residualArcs k edges (splitAmounts f edges)) with
    | none => simp only [audit] at h
    | some result =>
      rcases result with prices | ⟨_,cycle⟩
      · exact ⟨⟨prices,splitAmounts f edges,audits+1,
          visits+(4*n+2)*(residualArcs k edges (splitAmounts f edges)).length⟩,
          by simp only [optimizeCycleLoop,audit],by simpa only [audit] using h⟩
      · simp only [audit] at h
        obtain ⟨g,hmarks,_⟩ := h
        have hcard : g.marked.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ g.marked
        omega
  | succ fuel ih =>
    have h := cycleProgress hG f edges hnd hE
    cases audit : Sweep.residualAudit (residualArcs k edges (splitAmounts f edges)) with
    | none => simp only [audit] at h
    | some result =>
      rcases result with prices | ⟨_,cycle⟩
      · exact ⟨⟨prices,splitAmounts f edges,audits+1,
          visits+(4*n+2)*(residualArcs k edges (splitAmounts f edges)).length⟩,
          by simp only [optimizeCycleLoop,audit],by simpa only [audit] using h⟩
      · simp only [audit] at h
        obtain ⟨g,hmarks,heq⟩ := h
        obtain ⟨result,hs,hok⟩ := ih (audits+1)
          (visits+(4*n+2)*(residualArcs k edges (splitAmounts f edges)).length) g (by omega)
        refine ⟨result,?_,hok⟩
        rw [optimizeCycleLoop,audit]
        change optimizeCycleLoop k edges fuel (cancelPacked k edges (splitAmounts f edges) cycle) (audits+1)
          (visits+(4*n+2)*(residualArcs k edges (splitAmounts f edges)).length) = _
        rw [heq]
        exact hs

/-- Every prepared split DAG admits a checked output from the native
cycle solver, including zero capacity and empty strict support. -/
theorem solveSplitByCycles_spec {G : Fin n → Fin n → Prop} (hG : Acyclic G)
    (k : ℕ) (edges : List (Fin n × Fin n)) (hnd : edges.Nodup) (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    ∃ result, solveSplitByCycles k edges = some result ∧
      SparseCertificate.checkPacked k k result.prices edges result.amounts = true :=
  optimizeCycleLoop_spec hG edges hnd hE n 0 0 (bypassFlow G k) (Nat.le_add_left _ _)

private theorem cycleLoopWork (k : ℕ) (edges : List (Fin n × Fin n)) (fuel audits visits : ℕ)
    (values : List ℕ) {result : CycleSolution n}
    (h : optimizeCycleLoop k edges fuel values audits visits = some result) :
    result.audits ≤ audits+fuel+1 ∧ result.arcVisits ≤ visits+(fuel+1)*
      ((4*n+2)*(2*(arcs k (List.finRange n) edges).length)) := by
  let perAudit := (4*n+2)*(2*(arcs k (List.finRange n) edges).length)
  have hsize (values : List ℕ) : (4*n+2)*(residualArcs k edges values).length ≤ perAudit :=
    Nat.mul_le_mul_left _ (residualArcs_length k edges values)
  change result.audits ≤ audits+fuel+1 ∧ result.arcVisits ≤ visits+(fuel+1)*perAudit
  induction fuel generalizing audits visits values with
  | zero =>
    rw [optimizeCycleLoop] at h
    dsimp only at h
    split at h <;> try contradiction
    obtain rfl := Option.some.inj h
    have hs := hsize values
    simp only [Nat.zero_add,Nat.one_mul,Nat.add_zero]
    omega
  | succ fuel ih =>
    rw [optimizeCycleLoop] at h
    dsimp only at h
    split at h
    · contradiction
    · obtain rfl := Option.some.inj h
      have hs := hsize values
      change audits+1 ≤ audits+(fuel+1)+1 ∧
        visits+(4*n+2)*(residualArcs k edges values).length ≤ visits+(fuel+1+1)*perAudit
      rw [Nat.succ_mul (fuel+1) perAudit]
      omega
    · obtain ⟨ha,hv⟩ := ih _ _ _ h
      have hs := hsize values
      rw [Nat.succ_mul (fuel+1) perAudit]
      omega

/-- The successful run makes at most one final audit after at most n
cancellations. The scan count uses the actual sparse residual lists. -/
theorem solveSplitByCycles_work (k : ℕ) (edges : List (Fin n × Fin n)) {result : CycleSolution n}
    (h : solveSplitByCycles k edges = some result) :
    result.audits ≤ n+1 ∧ result.arcVisits ≤ (n+1)*((4*n+2)*(2*(arcs k (List.finRange n) edges).length)) := by
  simpa only [Nat.zero_add] using cycleLoopWork k edges n 0 0 _ h

end GreedyShortcuts.ChainCoverFlow.PriceInput
