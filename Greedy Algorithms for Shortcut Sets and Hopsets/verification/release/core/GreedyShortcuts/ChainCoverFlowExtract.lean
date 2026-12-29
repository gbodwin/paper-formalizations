import GreedyShortcuts.ChainCoverFlowCheck
import GreedyShortcuts.ChainCoverFullExtractionWork

/-! Connect the sparse sweep to the actual rows of an accepted packed
flow certificate. Only marked private vertices become original chains. -/
namespace GreedyShortcuts.ChainCoverFlow.Transport

open Finset DirectedPaths ChainUnion ChainCover CanonicalSegments SparseCertificate
open LinearDistancePreservers.ConsistentTiebreaking

variable {n k : ℕ}

private def addToTable (table : Vector (List (Fin (4*n+2) × ℕ)) (4*n+2)) (r : Row (Fin n)) :=
  if r.amount=0 then table else
    let u := compactIndex n r.arc.tail
    let v := compactIndex n r.arc.head
    let next := (v,r.amount)::table[u.val]
    table.set u.val next

private def prepared (rows : List (Row (Fin n))) : Vector (List (Fin (4*n+2) × ℕ)) (4*n+2) :=
  rows.reverse.foldl addToTable (Vector.replicate (4*n+2) [])

private theorem prepared_cons (r : Row (Fin n)) (rows : List (Row (Fin n))) :
    prepared (r::rows)=addToTable (prepared rows) r := by
  simp [prepared,List.foldl_append]

private theorem prepared_at (rows : List (Row (Fin n))) (i : Fin (4*n+2)) :
    (prepared rows)[i.val] = rows.filterMap (fun r =>
      if r.amount≠0 ∧ compactIndex n r.arc.tail=i then some (compactIndex n r.arc.head,r.amount) else none) := by
  induction rows with
  | nil => simp [prepared]
  | cons r rs ih =>
    rw [prepared_cons]
    by_cases hz : r.amount=0
    · simp [addToTable,hz,ih]
    · by_cases he : compactIndex n r.arc.tail=i
      · simp [addToTable,hz,he,ih]
      · have hv : (compactIndex n r.arc.tail).val≠i.val := fun h => he (Fin.ext h)
        simp [addToTable,hz,he,hv,ih]

private theorem prepared_size_sum (rows : List (Row (Fin n))) :
    (∑ i : Fin (4*n+2), (prepared rows)[i.val].length) =
      (rows.filter fun row => row.amount ≠ 0).length := by
  induction rows with
  | nil => simp [prepared]
  | cons row rest ih =>
    rw [prepared_cons]
    by_cases hz : row.amount=0
    · simpa [addToTable,hz] using ih
    · let u := compactIndex n row.arc.tail
      have h (i : Fin (4*n+2)) :
          (addToTable (prepared rest) row)[i.val].length =
            (prepared rest)[i.val].length + if i = u then 1 else 0 := by
        by_cases he : i = u
        · subst i
          simp [addToTable,hz,u]
        · have hv : (compactIndex n row.arc.tail).val ≠ i.val :=
            fun h => he (Fin.ext h.symm)
          simp [addToTable,hz,hv,he]
      rw [show (∑ i : Fin (4*n+2), (addToTable (prepared rest) row)[i.val].length) =
        ∑ i : Fin (4*n+2), ((prepared rest)[i.val].length + if i = u then 1 else 0) from
        Finset.sum_congr rfl (fun i _ => h i),Finset.sum_add_distrib,ih]
      simp [hz]

private theorem prepared_positive (rows : List (Row (Fin n))) (i : Fin (4*n+2))
    (q : Fin (4*n+2) × ℕ) (hq : q∈(prepared rows)[i.val]) : 0<q.2 := by
  rw [prepared_at] at hq
  obtain ⟨r,_,hr⟩ := List.mem_filterMap.mp hq
  split at hr
  · rename_i hguard
    have he := Option.some.inj hr
    exact (congrArg Prod.snd he) ▸ Nat.pos_of_ne_zero hguard.1
  · contradiction

private theorem prepared_weight (rows : List (Row (Fin n))) (x y : Vertex (Fin n)) :
    weightTo (prepared rows)[(compactIndex n x).val] (compactIndex n y) = amount rows x y := by
  rw [prepared_at]
  change weightTo (rows.filterMap (fun r =>
    if r.amount≠0 ∧ compactIndex n r.arc.tail=compactIndex n x then
      some (compactIndex n r.arc.head,r.amount) else none)) (compactIndex n y) =
    (rows.map (fun r => if (r.arc.tail,r.arc.head)=(x,y) then r.amount else 0)).sum
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases hz : r.amount=0 <;> by_cases hu : r.arc.tail=x <;> by_cases hv : r.arc.head=y <;>
      simp_all [weightTo,(compactIndex_injective n).eq_iff]

private noncomputable def indexEquiv (n : ℕ) : Vertex (Fin n) ≃ Fin (4*n+2) :=
  Equiv.ofBijective _ (compactIndex_bijective n)

private theorem weights_of_flow {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows) (v : Vertex (Fin n)) :
    weight (prepared rows)[(compactIndex n v).val]=∑ u, f.amount v u := by
  rw [weight_eq_sum_weightTo,← (indexEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  change weightTo (prepared rows)[(compactIndex n v).val] (compactIndex n u)=f.amount v u
  rw [prepared_weight,hrows]

private theorem incoming_of_flow {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows) (v : Vertex (Fin n)) :
    (∑ u : Fin (4*n+2), weightTo (prepared rows)[u.val] (compactIndex n v))=∑ u, f.amount u v := by
  rw [← (indexEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  change weightTo (prepared rows)[(compactIndex n u).val] (compactIndex n v)=f.amount u v
  rw [prepared_weight,hrows]

private def plan {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows)
    (htop : ∀ u v, u≠v → G u v → u<v) : Plan (4*n+2) k where
  source := compactIndex n .source
  sink := compactIndex n .sink
  outgoing := prepared rows
  distinct := fun h => by
    have hx := compactIndex_injective n h
    cases hx
  forward := by
    rintro i ⟨j,q⟩ hm
    obtain ⟨x,rfl⟩ := (compactIndex_bijective n).2 i
    obtain ⟨y,rfl⟩ := (compactIndex_bijective n).2 j
    have hp := (weightTo_positive_iff _ _ (prepared_positive rows _)).2 ⟨q,hm⟩
    rw [prepared_weight,←hrows] at hp
    exact compactIndex_edge_forward htop (f.edge_of_positive hp)
  positive := prepared_positive rows
  balance := by
    intro i
    obtain ⟨x,rfl⟩ := (compactIndex_bijective n).2 i
    rw [weights_of_flow f rows hrows x,incoming_of_flow f rows hrows x]
    simpa only [(compactIndex_injective n).eq_iff] using f.balance x

private theorem plan_edge {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows)
    (htop : ∀ u v, u≠v → G u v → u<v) (x y : Vertex (Fin n)) :
    (plan f rows hrows htop).edge (compactIndex n x) (compactIndex n y) ↔ f.supportEdge x y := by
  change (∃ q, (compactIndex n y,q)∈(prepared rows)[(compactIndex n x).val]) ↔ 0<f.amount x y
  rw [← weightTo_positive_iff _ _ (prepared_positive rows _),prepared_weight,←hrows]

private theorem plan_supported {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows)
    (htop : ∀ u v, u≠v → G u v → u<v) (x : Vertex (Fin n)) :
    (plan f rows hrows htop).supported (compactIndex n x) ↔ f.supportVertex x := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨y,rfl⟩ := (compactIndex_bijective n).2 u
    exact ⟨y,hu.imp (plan_edge f rows hrows htop x y).mp (plan_edge f rows hrows htop y x).mp⟩
  · rintro ⟨y,hy⟩
    exact ⟨compactIndex n y,hy.imp (plan_edge f rows hrows htop x y).mpr (plan_edge f rows hrows htop y x).mpr⟩

private def chainOfList {V : Type*} [Fintype V] [DecidableEq V] {R : V → V → Prop} (L : List V)
    (hL : L.Pairwise (fun u v => u≠v ∧ Reachable R u v)) : Chain R where
  length := L.length
  node := L.get
  injective := by
    have hn : L.Nodup := hL.imp (fun h => h.1)
    exact hn.injective_get
  forward i j hij := ((List.pairwise_iff_getElem.mp hL) _ _ i.isLt j.isLt hij).2

@[simp] private theorem mem_chainOfList {V : Type*} [Fintype V] [DecidableEq V] {R : V → V → Prop}
    (L : List V) (hL : L.Pairwise (fun u v => u≠v ∧ Reachable R u v)) (x : V) :
    x∈(chainOfList L hL).support ↔ x∈L := by
  simp only [Chain.support,mem_image,mem_univ,true_and]
  exact List.mem_iff_get.symm

/-- Execute the extraction on the submitted amounts and return original
vertex lists in chain order. The precondition is a legal packed flow. -/
def extractRows (k : ℕ) (rows : List (Row (Fin n))) : Option (Vector (List (Fin n)) k) :=
  (sweepLinear k (compactIndex n .source) (prepared rows)).map fun out =>
    Vector.ofFn (fun i => out[i.val].filterMap (compactMark n))

/-- Decode the same packed lists while retaining the main sweep count. -/
def extractRowsCounted (k : ℕ) (rows : List (Row (Fin n))) :
    Option (Vector (List (Fin n)) k × ℕ) :=
  (sweepLinearCounted k (compactIndex n .source) (prepared rows)).map fun result =>
    (Vector.ofFn (fun i => result.1[i.val].filterMap (compactMark n)),result.2)

/-- The counted extractor projects to the actual extractor, with one
outgoing sweep step per positive amount row. Initialization, packing
and final scans have their own linear or logarithmic-width costs. -/
theorem extractRowsCounted_spec (k : ℕ) (rows : List (Row (Fin n))) :
    (extractRowsCounted k rows).map Prod.fst = extractRows k rows ∧
    ∀ out visits, extractRowsCounted k rows = some (out,visits) →
      visits ≤ 1+(k.log2+12)*(4*n+2)+(5*k.log2+20)*rows.length := by
  obtain ⟨he,hw⟩ := sweepLinearCounted_spec k (compactIndex n .source) (prepared rows)
  unfold extractRowsCounted extractRows
  constructor
  · rw [← he,Option.map_map,Option.map_map]
    rfl
  · intro out visits hresult
    obtain ⟨⟨packed,count⟩,hpack,hcount⟩ := Option.map_eq_some_iff.mp hresult
    have hc := hw packed count hpack
    have hv : count = visits := congrArg Prod.snd hcount
    rw [prepared_size_sum,hv] at hc
    exact hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (List.length_filter_le _ _)) _)

/-- Pack the literal row list, charging the reverse scan, the indexed
table allocation, and a uniform charge for the work at each row. -/
private def preparedWithWork (rows : List (Row (Fin n))) :
    Vector (List (Fin (4*n+2) × ℕ)) (4*n+2) × ℕ :=
  let step := fun (state : Vector (List (Fin (4*n+2) × ℕ)) (4*n+2) × ℕ) r =>
    (addToTable state.1 r,state.2+8)
  rows.reverse.foldl step (Vector.replicate (4*n+2) [],(4*n+2)+rows.length+2)

private theorem preparedWithWork_spec (rows : List (Row (Fin n))) :
    (preparedWithWork rows).1 = prepared rows ∧
      (preparedWithWork rows).2 = (4*n+2)+9*rows.length+2 := by
  let step := fun (state : Vector (List (Fin (4*n+2) × ℕ)) (4*n+2) × ℕ) r =>
    (addToTable state.1 r,state.2+8)
  have hFold (input : List (Row (Fin n)))
      (initial : Vector (List (Fin (4*n+2) × ℕ)) (4*n+2) × ℕ) :
      (input.foldl step initial).1 = input.foldl addToTable initial.1 ∧
        (input.foldl step initial).2 = initial.2+8*input.length := by
    induction input generalizing initial with
    | nil => simp
    | cons row rest ih =>
      simp only [List.foldl_cons,List.length_cons,Nat.mul_succ]
      obtain ⟨hOut,hWork⟩ := ih (step initial row)
      exact ⟨hOut,by rw [hWork]; dsimp only [step]; omega⟩
  obtain ⟨hOut,hWork⟩ := hFold rows.reverse (Vector.replicate (4*n+2) [],(4*n+2)+rows.length+2)
  refine ⟨hOut,?_⟩
  change (rows.reverse.foldl step (Vector.replicate (4*n+2) [],(4*n+2)+rows.length+2)).2 = _
  rw [hWork,List.length_reverse]
  omega

/-- The counted successful extraction includes row packing, bucket and
table initialization, the main sweep, reversal and mark decoding. -/
def extractRowsWithWork (k : ℕ) (rows : List (Row (Fin n))) :
    Option (Vector (List (Fin n)) k × ℕ) :=
  let prepared := preparedWithWork rows
  (sweepLinearWithWork k (compactIndex n .source) prepared.1).map fun (out,work) =>
    let histories := ((List.finRange k).map (fun i => out[i.val].length)).sum
    (Vector.ofFn (fun i => out[i.val].filterMap (compactMark n)),prepared.2+work+histories+2*k+1)

theorem extractRowsWithWork_fst (k : ℕ) (rows : List (Row (Fin n))) :
    (extractRowsWithWork k rows).map Prod.fst = extractRows k rows := by
  rw [extractRows,← sweepLinearWithWork_fst]
  simp only [extractRowsWithWork,(preparedWithWork_spec rows).1,Option.map_map]
  rfl

/-- Legal packed amounts yield the original extraction and a bound on
the complete extraction count in the source-level word model. -/
theorem extractRowsWithWork_of_flow {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows)
    (htop : ∀ u v, u≠v → G u v → u<v) :
    ∃ out work, extractRowsWithWork k rows = some (out,work) ∧ extractRows k rows = some out ∧
      (∑ i : Fin k, out[i.val].length) ≤ 4*n+2 ∧
      work ≤ (k.log2+17)*(4*n+2)+(2*k.log2+9)*k+(5*k.log2+29)*rows.length+2*k.log2+14 := by
  let P := plan f rows hrows htop
  obtain ⟨packed,work,hSweep,hOutput,hBudget⟩ := P.sweepLinearWithWork_spec
  have hTable := preparedWithWork_spec rows
  change sweepLinearWithWork k (compactIndex n .source) (prepared rows) = some (packed,work) at hSweep
  rw [show (∑ v : Fin (4*n+2), P.outgoing[v.val].length) =
      ∑ v : Fin (4*n+2), (prepared rows)[v.val].length from rfl,prepared_size_sum] at hBudget
  have hRows := Nat.mul_le_mul_left (5*k.log2+20)
    (List.length_filter_le (fun row => decide (row.amount ≠ 0)) rows)
  have hSize := P.output_sum_length_le hOutput
  let decoded := Vector.ofFn (fun i : Fin k => packed[i.val].filterMap (compactMark n))
  let total := (preparedWithWork rows).2+work+
    ((List.finRange k).map (fun i => packed[i.val].length)).sum+2*k+1
  have hRun : extractRowsWithWork k rows = some (decoded,total) := by
    simp only [extractRowsWithWork,hTable.1,hSweep,Option.map_some,decoded,total]
  refine ⟨decoded,total,hRun,?_,?_,?_⟩
  · simpa only [extractRowsWithWork_fst,Option.map_some] using congrArg (Option.map Prod.fst) hRun
  · refine (Finset.sum_le_sum fun i _ => ?_).trans hSize
    simpa only [decoded,Vector.getElem_ofFn] using List.length_filterMap_le (compactMark n) packed[i.val]
  · dsimp only [total]
    rw [← List.sum_ofFn,List.ofFn_eq_map] at hSize
    rw [hTable.2,show (k.log2+17)*(4*n+2) = (k.log2+15)*(4*n+2)+2*(4*n+2) by ring,
      show (2*k.log2+9)*k = (2*k.log2+7)*k+2*k by ring,
      show (5*k.log2+29)*rows.length = (5*k.log2+20)*rows.length+9*rows.length by ring]
    omega

/-- The positive rows of an integral flow give the common plan used by
both the pure sweep and the WordRAM extractor. -/
def extractionPlan {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows)
    (htop : ∀ u v, u≠v → G u v → u<v) : Plan (4*n+2) k := plan f rows hrows htop

theorem extractionPlan_outgoing {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows)
    (htop : ∀ u v, u≠v → G u v → u<v) (i : Fin (4*n+2)) :
    (extractionPlan f rows hrows htop).outgoing[i.val] = rows.filterMap (fun r =>
      if r.amount≠0 ∧ compactIndex n r.arc.tail=i then some (compactIndex n r.arc.head,r.amount) else none) :=
  prepared_at rows i

/-- Every disjoint sweep output on the positive support projects to an
extraction of the original flow. The projection uses only marked slots. -/
theorem extractionPlan_output {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows)
    (htop : ∀ u v, u≠v → G u v → u<v) (raw : Vector (List (Fin (4*n+2))) k)
    (hs : (extractionPlan f rows hrows htop).Output raw) :
    ∃ X : Extraction f, ∀ i : Fin k, raw[i.val].filterMap (compactMark n) = markedVertices (X.family i) := by
  classical
  let P := plan f rows hrows htop
  let e := indexEquiv n
  have he (v : Vertex (Fin n)) : e v=compactIndex n v := rfl
  have hreach {a b : Fin (4*n+2)} (h : Reachable P.edge a b) : Reachable f.supportEdge (e.symm a) (e.symm b) := by
    obtain ⟨p,hp⟩ := h
    refine ⟨p.map (DirectedMap.hom e.symm e.symm.injective),DirectedMap.allowed_map e.symm e.symm.injective ?_ p hp⟩
    intro x y hxy
    apply (plan_edge f rows hrows htop (e.symm x) (e.symm y)).mp
    simpa only [← he,e.apply_symm_apply] using hxy
  let L (i : Fin k) := raw[i.val].map e.symm
  have hp (i : Fin k) : (L i).Pairwise (fun u v => u≠v ∧ Reachable f.supportEdge u v) :=
    List.pairwise_map.mpr ((hs.chains i).imp (fun h => ⟨fun heq => h.1 (e.symm.injective heq),hreach h.2⟩))
  have hm (i : Fin k) (x : Vertex (Fin n)) : x∈L i ↔ e x∈raw[i.val] := by
    change x∈raw[i.val].map e.symm ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨y,hy,heq⟩
      have hh : y=e x := by rw [← heq,e.apply_symm_apply]
      exact hh ▸ hy
    · intro hx
      exact ⟨e x,hx,e.symm_apply_apply x⟩
  let X : Extraction f := {
    family := fun i => chainOfList (L i) (hp i)
    disjoint := by
      intro i j hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hs.disjoint i j hne (e x) ((hm i x).mp ((mem_chainOfList _ _ _).mp hx))
        ((hm j x).mp ((mem_chainOfList _ _ _).mp hy))
    covers := by
      intro x
      simp only [coveredVertices,mem_biUnion,mem_univ,true_and,mem_chainOfList,hm]
      exact (hs.covered (e x)).trans (plan_supported f rows hrows htop x)
  }
  refine ⟨X,?_⟩
  intro i
  simp only [markedVertices,X,chainOfList,List.ofFn_get,L,List.filterMap_map,Function.comp_def]
  apply List.filterMap_congr
  intro a _
  have hh : compactIndex n (e.symm a)=a := e.apply_symm_apply a
  exact (congrArg (compactMark n) hh).symm.trans (compactMark_index _ _)

theorem extractRows_spec {G : Fin n → Fin n → Prop} (f : Flow G k k)
    (rows : List (Row (Fin n))) (hrows : f.amount=amount rows)
    (htop : ∀ u v, u≠v → G u v → u<v) :
    ∃ X : Extraction f, ∃ out : Vector (List (Fin n)) k, extractRows k rows=some out ∧
      ∀ i : Fin k, out[i.val]=markedVertices (X.family i) := by
  classical
  let P := extractionPlan f rows hrows htop
  obtain ⟨raw,hr,hs⟩ := P.sweepLinear_spec
  obtain ⟨X,hX⟩ := extractionPlan_output f rows hrows htop raw hs
  let out : Vector (List (Fin n)) k := Vector.ofFn (fun i => raw[i.val].filterMap (compactMark n))
  refine ⟨X,out,?_,?_⟩
  · change (sweepLinear k P.source P.outgoing).map _ = some out
    rw [hr]
    rfl
  · intro i
    simpa only [out,Vector.getElem_ofFn] using hX i

/-- Generate split rows, verify the supplied optimum and extract its
actual chain lists. Original vertex indices must be in topological order. -/
def certifiedExtract (k : ℕ) (price : Vector ℤ (4*n+2)) (edges : List (Fin n × Fin n))
    (values : List ℕ) : Option (Vector (List (Fin n)) k) :=
  if checkPacked k k price edges values then
    extractRows k ((arcs k (List.finRange n) edges).zipWith Row.mk values)
  else none

theorem certifiedExtract_cover {G : Fin n → Fin n → Prop} (hG : Acyclic G) (hk : 0<k)
    (htop : ∀ u v, u≠v → G u v → u<v) (price : Vector ℤ (4*n+2))
    (edges : List (Fin n × Fin n)) (values : List ℕ) (hedges : edges.Nodup)
    (he : ∀ u v, (u,v)∈edges ↔ u≠v ∧ G u v) (hc : checkPacked k k price edges values=true) :
    ∃ out : Vector (List (Fin n)) k, certifiedExtract k price edges values=some out ∧
      ∃ C : Fin k → Chain G, Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
        (∀ i : Fin k, out[i.val]=List.ofFn (C i).node) ∧
        ∀ (s t : Fin n) (p : DWalk s t), Allowed G p →
          (p.support.toFinset \ coveredVertices C).card≤n/k := by
  obtain ⟨f,hrows,hf⟩ := checkPacked_sound price edges values hedges he hc
  obtain ⟨X,out,ho,hout⟩ := extractRows_spec f _ hrows htop
  refine ⟨out,by simp [certifiedExtract,hc,ho],X.output,X.output_disjoint,?_,?_⟩
  · intro i
    rw [hout i,Extraction.output,projectedChain]
    exact (List.ofFn_get _).symm
  · intro s t p hp
    simpa only [Fintype.card_fin] using optimum_cover hG hk hf X p hp

end GreedyShortcuts.ChainCoverFlow.Transport
