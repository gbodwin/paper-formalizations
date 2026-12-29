import GreedyShortcuts.ChainCoverAuxiliaryOptima
import GreedyShortcuts.ChainCoverGreedyInput

/-! An ordinary exact integral min-cost-flow solver for the literal
packed requests suffices for both raw-record greedy runs. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open Finset DirectedPaths
open PriceInput

private def packedSplitArc (n : ℕ) (a : Arc (Fin n)) : BoundedArc (4*n+2) :=
  ⟨⟨compactIndex n a.tail,compactIndex n a.head,a.price⟩,a.limit⟩

private abbrev splitRows (p : Prepared) (ell : ℕ) :=
  arcs (min ell p.labels.size) (List.finRange p.labels.size) p.edges

private theorem splitRequest_arcs (p : Prepared) (ell : ℕ) :
    (preparedSplitRequest p ell).arcs = (splitRows p ell).map (packedSplitArc p.labels.size) := rfl

private theorem edge_test {p : Prepared} {records : List (ℕ × ℕ)} (hp : p.Matches records)
    (u v : Fin p.labels.size) :
    (u,v) ∈ p.edges ↔ u ≠ v ∧ p.graph u v :=
  ⟨fun h => ⟨ne_of_lt (hp.forward u v h),h⟩,And.right⟩

theorem splitRequest_injective {p : Prepared} {records : List (ℕ × ℕ)} (hp : p.Matches records)
    (ell : ℕ) : Function.Injective (preparedSplitRequest p ell).ends := by
  apply Request.ends_injective_of_nodup
  rw [splitRequest_arcs,List.map_map]
  have h := arcs_endpoints_nodup (min ell p.labels.size) (List.finRange p.labels.size)
    p.edges (List.nodup_finRange _) hp.nodup
  have hi := compactIndex_injective p.labels.size
  have hmap : Function.Injective (Prod.map (compactIndex p.labels.size) (compactIndex p.labels.size)) :=
    fun _ _ he => Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))
  simpa only [List.map_map,Function.comp_def,packedSplitArc,Prod.map_apply] using
    h.map hmap

theorem splitRequest_row_spec {p : Prepared} {records : List (ℕ × ℕ)} (hp : p.Matches records)
    (ell : ℕ) (i : (preparedSplitRequest p ell).Row) :
    let r := (preparedSplitRequest p ell).atRow i
    let e := splitEquiv p.labels.size
    let x := e.symm r.arc.tail
    let y := e.symm r.arc.head
    edge p.graph x y ∧ r.limit = capacity p.graph (min ell p.labels.size) x y ∧
      r.arc.cost = cost x y := by
  dsimp only
  have hm : (preparedSplitRequest p ell).atRow i ∈ (preparedSplitRequest p ell).arcs :=
    List.getElem_mem i.isLt
  rw [splitRequest_arcs,List.mem_map] at hm
  obtain ⟨a,ha,he⟩ := hm
  rw [← he]
  have ht := (arcs_spec p.graph (min ell p.labels.size) (List.finRange p.labels.size) p.edges
    (by simp) (edge_test hp) a).mp ha
  let e := splitEquiv p.labels.size
  change edge p.graph (e.symm (e a.tail)) (e.symm (e a.head)) ∧
    a.limit = capacity p.graph (min ell p.labels.size) (e.symm (e a.tail)) (e.symm (e a.head)) ∧
    a.price = cost (e.symm (e a.tail)) (e.symm (e a.head))
  simpa only [Equiv.symm_apply_apply] using ht

theorem splitRequest_row_exists {p : Prepared} {records : List (ℕ × ℕ)} (hp : p.Matches records)
    (ell : ℕ) (x y : Vertex (Fin p.labels.size)) (he : edge p.graph x y) :
    ∃ i : (preparedSplitRequest p ell).Row,
      (preparedSplitRequest p ell).ends i = (splitEquiv p.labels.size x,splitEquiv p.labels.size y) := by
  let a : Arc (Fin p.labels.size) :=
    ⟨x,y,capacity p.graph (min ell p.labels.size) x y,cost x y⟩
  have ha := (arcs_spec p.graph (min ell p.labels.size) (List.finRange p.labels.size) p.edges
    (by simp) (edge_test hp) a).mpr ⟨he,rfl,rfl⟩
  have hm : packedSplitArc p.labels.size a ∈ (preparedSplitRequest p ell).arcs := by
    rw [splitRequest_arcs,List.mem_map]
    exact ⟨a,ha,rfl⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  refine ⟨i,?_⟩
  change (((preparedSplitRequest p ell).arcs.get i).arc.tail,
    ((preparedSplitRequest p ell).arcs.get i).arc.head) = _
  rw [hi]
  rfl

theorem splitRequest_capacity {p : Prepared} {records : List (ℕ × ℕ)} (hp : p.Matches records)
    (ell : ℕ) (x y : Vertex (Fin p.labels.size)) :
    let R := preparedSplitRequest p ell
    let e := splitEquiv p.labels.size
    R.capacity (e x) (e y) = capacity p.graph (min ell p.labels.size) x y := by
  classical
  let R := preparedSplitRequest p ell
  let e := splitEquiv p.labels.size
  change R.capacity (e x) (e y) = capacity p.graph (min ell p.labels.size) x y
  by_cases he : edge p.graph x y
  · obtain ⟨i,hi⟩ := splitRequest_row_exists hp ell x y he
    change R.ends i = (e x,e y) at hi
    have hr := (splitRequest_row_spec hp ell i).2.1
    change (R.atRow i).limit =
      capacity p.graph (min ell p.labels.size) (e.symm (R.ends i).1) (e.symm (R.ends i).2) at hr
    have hcap := R.matrix_atRow (splitRequest_injective hp ell) (fun i => (R.atRow i).limit) i
    rw [hi,Prod.fst,Prod.snd] at hcap
    change R.capacity (e x) (e y) = _ at hcap
    rw [hi] at hr
    exact hcap.trans (by simpa only [Equiv.symm_apply_apply] using hr)
  · have hn : ¬ ∃ i, R.ends i = (e x,e y) := by
      rintro ⟨i,hi⟩
      have hr := (splitRequest_row_spec hp ell i).1
      change edge p.graph (e.symm (R.ends i).1) (e.symm (R.ends i).2) at hr
      rw [hi] at hr
      exact he (by simpa only [Equiv.symm_apply_apply] using hr)
    change R.matrix _ _ _ = _
    rw [R.matrix_missing _ hn,capacity,ite_eq_right he]

theorem splitRequest_supply (p : Prepared) (ell : ℕ) (x : Vertex (Fin p.labels.size)) :
    let k := min ell p.labels.size
    let R := preparedSplitRequest p ell
    let e := splitEquiv p.labels.size
    R.supply[(e x).val] =
      (if x = .source then (k : ℤ) else 0) - (if x = .sink then (k : ℤ) else 0) := by
  let k := min ell p.labels.size
  let e := splitEquiv p.labels.size
  dsimp only
  change (Vector.ofFn (fun i => if i = e .source then (k : ℤ) else
    if i = e .sink then -(k : ℤ) else 0))[(e x).val] = _
  rw [Vector.getElem_ofFn]
  change (if e x = e .source then (k : ℤ) else if e x = e .sink then -(k : ℤ) else 0) = _
  simp only [Equiv.apply_eq_iff_eq]
  cases x <;> simp [k]

/-- Pull back an ordinary feasible solution in packed coordinates. -/
noncomputable def splitFlowOfMatrix {p : Prepared} {records : List (ℕ × ℕ)} (hp : p.Matches records)
    (ell : ℕ) (f : Fin (4*p.labels.size+2) → Fin (4*p.labels.size+2) → ℕ)
    (hf : (preparedSplitRequest p ell).MatrixFeasible f) :
    ChainCoverFlow.Flow p.graph (min ell p.labels.size) (min ell p.labels.size) where
  amount := fun x y => f (splitEquiv p.labels.size x) (splitEquiv p.labels.size y)
  bounded := fun x y => (hf.1 _ _).trans_eq (splitRequest_capacity hp ell x y)
  balance := by
    let e := splitEquiv p.labels.size
    intro x
    have hb := hf.2 (e x)
    change (∑ y, (f (e x) y : ℤ)) - (∑ y, (f y (e x) : ℤ)) =
      (preparedSplitRequest p ell).supply[(e x).val] at hb
    rw [← e.sum_comp,← e.sum_comp,splitRequest_supply p ell x] at hb
    rw [← Nat.cast_sum,← Nat.cast_sum] at hb
    change ((∑ y, f (e x) (e y)) + (if x = .sink then min ell p.labels.size else 0)) =
      ((∑ y, f (e y) (e x)) + (if x = .source then min ell p.labels.size else 0))
    split_ifs at hb ⊢ <;> omega

noncomputable def matrixOfSplitFlow {p : Prepared} {ell : ℕ}
    (f : ChainCoverFlow.Flow p.graph (min ell p.labels.size) (min ell p.labels.size))
    (u v : Fin (4*p.labels.size+2)) : ℕ :=
  f.amount ((splitEquiv p.labels.size).symm u) ((splitEquiv p.labels.size).symm v)

theorem matrixOfSplitFlow_feasible {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ)
    (f : ChainCoverFlow.Flow p.graph (min ell p.labels.size) (min ell p.labels.size)) :
    (preparedSplitRequest p ell).MatrixFeasible (matrixOfSplitFlow f) := by
  let e := splitEquiv p.labels.size
  constructor
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    rw [splitRequest_capacity hp ell x y]
    simpa only [matrixOfSplitFlow,e,Equiv.symm_apply_apply] using f.bounded x y
  · intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    change (∑ y, (matrixOfSplitFlow f (e x) y : ℤ)) -
      (∑ y, (matrixOfSplitFlow f y (e x) : ℤ)) =
      (preparedSplitRequest p ell).supply[(e x).val]
    rw [← e.sum_comp,← e.sum_comp,splitRequest_supply p ell x]
    simp only [matrixOfSplitFlow,e,Equiv.symm_apply_apply]
    rw [← Nat.cast_sum,← Nat.cast_sum]
    have hb := f.balance x
    split_ifs at hb ⊢ <;> omega

theorem splitFlowOfMatrix_cost {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) (f : Fin (4*p.labels.size+2) → Fin (4*p.labels.size+2) → ℕ)
    (hf : (preparedSplitRequest p ell).MatrixFeasible f) :
    (splitFlowOfMatrix hp ell f hf).totalCost = (preparedSplitRequest p ell).MatrixCost f := by
  let R := preparedSplitRequest p ell
  let e := splitEquiv p.labels.size
  have h := R.matrixCost_eq_sum (splitRequest_injective hp ell) f hf
    (fun u v => cost (e.symm u) (e.symm v)) (fun i => (splitRequest_row_spec hp ell i).2.2)
  rw [h,ChainCoverFlow.Flow.totalCost,←e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y, (f (e x) (e y) : ℤ)*cost x y) =
    ∑ y, (f (e x) y : ℤ)*cost (e.symm (e x)) (e.symm y)
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]

theorem splitFlowOfMatrix_optimal {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) (f : Fin (4*p.labels.size+2) → Fin (4*p.labels.size+2) → ℕ)
    (hf : (preparedSplitRequest p ell).MatrixOptimum f) :
    (splitFlowOfMatrix hp ell f hf.1).IsMinCost := by
  intro g
  let M := matrixOfSplitFlow g
  have hm := matrixOfSplitFlow_feasible hp ell g
  have hc := hf.2 M hm
  have he : (splitFlowOfMatrix hp ell M hm).totalCost = g.totalCost := by
    unfold ChainCoverFlow.Flow.totalCost
    simp only [splitFlowOfMatrix,M,matrixOfSplitFlow,Equiv.symm_apply_apply]
  rw [splitFlowOfMatrix_cost hp ell f hf.1,←he,splitFlowOfMatrix_cost hp ell M hm]
  exact hc

/-- Exact optimization of the literal first packed request implies the
existing split model's optimum, serialized in the response order. -/
theorem splitRequest_returned_optimum {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) (values : List ℕ)
    (h : (preparedSplitRequest p ell).ReturnedOptimum values) :
    ∃ f : ChainCoverFlow.Flow p.graph (min ell p.labels.size) (min ell p.labels.size),
      f.IsMinCost ∧ values = (splitRows p ell).map (fun a => f.amount a.tail a.head) := by
  let R := preparedSplitRequest p ell
  obtain ⟨q,hq,ho⟩ := h
  have hopt := (R.matrixOptimum_iff_rowsOptimum (splitRequest_injective hp ell) q).mpr ho
  let f := splitFlowOfMatrix hp ell (R.matrix q) hopt.1
  refine ⟨f,splitFlowOfMatrix_optimal hp ell _ hopt,?_⟩
  rw [hq]
  apply List.ext_getElem
  · change (List.ofFn q).length = (_ : List ℕ).length
    rw [List.length_ofFn,splitRequest_arcs,List.length_map,List.length_map]
  · intro i hi hj
    simp only [Request.serialize,List.getElem_ofFn,List.getElem_map]
    have hrow : i < R.arcs.length := by
      change i < (List.ofFn q).length at hi
      rwa [List.length_ofFn] at hi
    have hsplit : i < (splitRows p ell).length := by simpa only [List.length_map] using hj
    let j : R.Row := ⟨i,hrow⟩
    have ht : R.atRow j = packedSplitArc p.labels.size (splitRows p ell)[i] := by
      unfold Request.atRow
      simp only [R,splitRequest_arcs,List.getElem_map,j]
    have hs := R.matrix_atRow (splitRequest_injective hp ell) q j
    unfold Request.ends at hs
    rw [ht] at hs
    exact hs.symm

/-- Exact optimization of the literal auxiliary request gives the
existing residual flow model's optimum, in the actual response order. -/
theorem priceRequest_returned_optimum {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ)
    (f : ChainCoverFlow.Flow p.graph (min ell p.labels.size) (min ell p.labels.size)) (values : List ℕ) :
    let k := min ell p.labels.size
    let first := (splitRows p ell).map (fun a => f.amount a.tail a.head)
    let r := residualArcs k p.edges first
    let e := splitEquiv p.labels.size
    (preparedPriceRequest p ell first).ReturnedOptimum values →
      ∃ g : FlowPriceTransport.Flow f.residual,
        g.IsMinCost (ChainCoverFlow.Flow.residualPrice p.graph) ∧
        values = serializeAuxiliary r (fun v => g.start (e.symm v))
          (fun u v => g.amount (e.symm u) (e.symm v)) := by
  dsimp only
  intro h
  let k := min ell p.labels.size
  let first := (splitRows p ell).map (fun a => f.amount a.tail a.head)
  let r := residualArcs k p.edges first
  let e := splitEquiv p.labels.size
  let C := ChainCoverFlow.Flow.residualPrice p.graph
  let cost := fun u v => C (e.symm u) (e.symm v)
  have hG := Prepared.acyclic hp
  have hinj := AuxiliaryModel.endpoints_injective r
    (residualArcs_endpoints_nodup hG f p.edges hp.nodup (edge_test hp))
  have hmem (x y : Vertex (Fin p.labels.size)) (c : ℤ) :
      (⟨e x,e y,c⟩ : FlowPriceTransport.Sweep.Arc _) ∈ r ↔ f.residual x y ∧ c = C x y :=
    mem_residualArcs_iff hG f p.edges (edge_test hp) x y c
  have he (x y : Vertex (Fin p.labels.size)) : AuxiliaryModel.edge r (e x) (e y) ↔ f.residual x y := by
    constructor
    · rintro ⟨c,hc⟩
      exact ((hmem x y c).mp hc).1
    · intro hr
      exact ⟨C x y,(hmem x y (C x y)).mpr ⟨hr,rfl⟩⟩
  have hcost (a : FlowPriceTransport.Sweep.Arc _) (ha : a ∈ r) : a.cost = cost a.tail a.head := by
    rcases a with ⟨u,v,c⟩
    have hm : (⟨e (e.symm u),e (e.symm v),c⟩ : FlowPriceTransport.Sweep.Arc _) ∈ r := by
      simpa only [Equiv.apply_symm_apply] using ha
    exact ((hmem (e.symm u) (e.symm v) c).mp hm).2
  obtain ⟨g,hopt,hserialize⟩ := AuxiliaryModel.returned_optimum r hinj cost hcost values h
  let g' := FlowPriceTransport.Flow.pullback e he g
  have hcomp (x y : Vertex (Fin p.labels.size)) : C x y = cost (e x) (e y) := by
    simp only [cost,Equiv.symm_apply_apply]
  refine ⟨g',FlowPriceTransport.Flow.pullback_optimal e he C cost hcomp hopt,?_⟩
  simpa only [g',FlowPriceTransport.Flow.pullback,e,Equiv.apply_symm_apply] using hserialize

/-- The external contract uses ordinary packed feasibility and optimality.
It does not require particular price certificates or particular optimal
amount choices. -/
def ExactPackedResponses (solve : {n : ℕ} → Request n → Option (List ℕ)) : Prop :=
  ∀ {n : ℕ} (R : Request n), (∃ q : R.Amounts, R.RowsFeasible q) →
    ∃ values, solve R = some values ∧ R.ReturnedOptimum values

theorem splitRequest_has_feasible_rows {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) :
    ∃ q : (preparedSplitRequest p ell).Amounts, (preparedSplitRequest p ell).RowsFeasible q := by
  obtain ⟨f,_⟩ := ChainCoverFlow.Flow.optimum_exists (Prepared.acyclic hp) (min ell p.labels.size)
  let R := preparedSplitRequest p ell
  exact ⟨_,R.rowsFeasible_of_matrix (splitRequest_injective hp ell)
    (matrixOfSplitFlow_feasible hp ell f)⟩

private def unitStarts {n : ℕ} (r : List (FlowPriceTransport.Sweep.Arc n)) :
    FlowPriceTransport.Flow (AuxiliaryModel.edge r) where
  amount := fun _ _ => 0
  start := fun _ => 1
  allowed := fun _ _ h => (Nat.not_lt_zero _ h).elim
  amount_le := fun _ _ => Nat.zero_le _
  start_le := fun v => by rw [Fintype.card_fin]; have := v.isLt; omega
  balance := fun _ => by simp

theorem acceptedCover_of_exact_packed (solve : {n : ℕ} → Request n → Option (List ℕ))
    (hs : ExactPackedResponses solve) (records : List (ℕ × ℕ)) (total ell : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : CanonicalSegments.Acyclic (edgeGraph (originalEdges total records))) :
    (acceptedCover solve records total ell bound he hle).isSome = true := by
  obtain ⟨p,hp⟩ := prepare_complete records total bound
    (fun s q hq => hG s q ((original_walk_iff records q).mpr hq))
  by_cases hz : p.labels.size = 0
  · have hh := coverWithSolver_of_responses solve hp ell (first := []) (second := [])
      (fun hn => (hn hz).elim) (fun hn => (hn hz).elim)
    rw [coverFromFlows,ite_eq_left hz,← acceptedCover_payload solve records total ell bound he hle] at hh
    simpa only [Option.isSome_map,Option.isSome_some] using congrArg Option.isSome hh
  · have hmatch := prepare_sound hp
    let k := min ell p.labels.size
    let R := preparedSplitRequest p ell
    obtain ⟨a,ha,hao⟩ := hs R (splitRequest_has_feasible_rows hmatch ell)
    obtain ⟨f,hf,hfa⟩ := splitRequest_returned_optimum hmatch ell a hao
    let first := (splitRows p ell).map (fun arc => f.amount arc.tail arc.head)
    have hfirst : solve (preparedSplitRequest p ell) = some first := ha.trans (congrArg some hfa)
    let r := residualArcs k p.edges first
    let R' := AuxiliaryModel.request r
    have hinj' := AuxiliaryModel.endpoints_injective r
      (residualArcs_endpoints_nodup (Prepared.acyclic hmatch) f p.edges hmatch.nodup (edge_test hmatch))
    have hmat' := AuxiliaryModel.matrixOfFlow_feasible hinj' (unitStarts r)
    obtain ⟨b,hb,hbo⟩ := hs R' ⟨_,R'.rowsFeasible_of_matrix hinj' hmat'⟩
    obtain ⟨g,hg,hgb⟩ := priceRequest_returned_optimum hmatch ell f b hbo
    exact acceptedCover_of_optima solve records total ell hp bound he hle f hf g hg
      (fun _ => hfirst) (fun _ => hb.trans (congrArg some hgb))

theorem rawRuns_of_exact_packed (solve : {n : ℕ} → Request n → Option (List ℕ))
    (hs : ExactPackedResponses solve) (records : List (ℕ × ℕ)) (total ell D : ℕ)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (hG : CanonicalSegments.Acyclic (edgeGraph (originalEdges total records))) :
    (originalRun solve records total ell D bound he hle hG).isSome = true ∧
      (referenceRun solve records total ell D bound he hle hG).isSome = true := by
  simpa only [originalRun,referenceRun,Option.isSome_map,and_self] using
    acceptedCover_of_exact_packed solve hs records total ell bound he hle hG

end GreedyShortcuts.ChainCoverFlow.SparseInput
