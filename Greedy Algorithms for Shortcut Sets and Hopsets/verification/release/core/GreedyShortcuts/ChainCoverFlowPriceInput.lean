import GreedyShortcuts.ChainCoverFlowPriceSweep
import GreedyShortcuts.ChainCoverFlowExistence
import GreedyShortcuts.DirectedMap

/-! Build the auxiliary solver input directly from the packed split flow.
Use one artificial source and one unit of demand per split vertex. -/
namespace GreedyShortcuts.ChainCoverFlow.PriceInput

open Finset DirectedPaths CanonicalSegments
open LinearDistancePreservers.ConsistentTiebreaking
open GreedyShortcuts.FlowPriceTransport

variable {n : ℕ}

private def forward (a : Arc (Fin n)) : Sweep.Arc (4*n+2) :=
  ⟨compactIndex n a.tail,compactIndex n a.head,a.price⟩

private def backward (a : Arc (Fin n)) : Sweep.Arc (4*n+2) :=
  ⟨compactIndex n a.head,compactIndex n a.tail,-a.price⟩

private def residualRow (a : Arc (Fin n)) (value : ℕ) : List (Sweep.Arc (4*n+2)) :=
  (if value < a.limit then [forward a] else []) ++
  (if 0 < value then [backward a] else [])

private theorem mem_residualRow (a : Arc (Fin n)) (value : ℕ) (b : Sweep.Arc (4*n+2)) :
    b ∈ residualRow a value ↔
      (value < a.limit ∧ b = forward a) ∨ (0 < value ∧ b = backward a) := by
  by_cases hf : value < a.limit <;> by_cases hb : 0 < value <;>
    simp [residualRow,hf,hb]

/-- The packed residual arcs, in split-input order, forward before
backward when both residual directions exist. -/
def residualArcs (cap : ℕ) (edges : List (Fin n × Fin n)) (values : List ℕ) :
    List (Sweep.Arc (4*n+2)) :=
  ((arcs cap (List.finRange n) edges).zip values).flatMap (fun p => residualRow p.1 p.2)

private theorem zip_map_self {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map (fun a => (a,f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem residualArcs_length (cap : ℕ) (edges : List (Fin n × Fin n)) (values : List ℕ) :
    (residualArcs cap edges values).length ≤ 2*(arcs cap (List.finRange n) edges).length := by
  have h (rows : List (Arc (Fin n) × ℕ)) :
      (rows.flatMap (fun p => residualRow p.1 p.2)).length ≤ 2*rows.length := by
    induction rows with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have ha : (residualRow a.1 a.2).length ≤ 2 := by
        unfold residualRow
        split <;> split <;> simp
      omega
  exact (h _).trans (by simp [List.length_zip])

/-- Every packed residual row inherits the absolute cost of a split row. -/
theorem residualArcs_cost_abs_le (cap : ℕ) (edges : List (Fin n × Fin n)) (values : List ℕ)
    (b : Sweep.Arc (4*n+2)) (hb : b ∈ residualArcs cap edges values) :
    b.cost.natAbs ≤ 1 := by
  obtain ⟨row,hrow,hm⟩ := List.mem_flatMap.mp hb
  have hp := arcs_cost_abs_le cap (List.finRange n) edges row.1 (List.of_mem_zip hrow).1
  rcases (mem_residualRow row.1 row.2 b).mp hm with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact hp
  · simpa only [backward,Int.natAbs_neg] using hp

/-- The literal packed arc list includes exactly the available residual
directions and carries their signed costs. -/
theorem mem_residualArcs_iff {G : Fin n → Fin n → Prop} {cap value : ℕ}
    (hG : Acyclic G) (f : ChainCoverFlow.Flow G cap value) (edges : List (Fin n × Fin n))
    (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v)
    (x y : Vertex (Fin n)) (c : ℤ) :
    (⟨compactIndex n x,compactIndex n y,c⟩ : Sweep.Arc (4*n+2)) ∈
      residualArcs cap edges ((arcs cap (List.finRange n) edges).map (fun a => f.amount a.tail a.head)) ↔
        f.residual x y ∧ c = ChainCoverFlow.Flow.residualPrice G x y := by
  rw [residualArcs,zip_map_self,List.mem_flatMap]
  constructor
  · rintro ⟨q,hq,hres⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hedge,hlim,hcost⟩ := (arcs_spec G cap (List.finRange n) edges List.mem_finRange hE a).mp ha
    rcases (mem_residualRow a _ _).mp hres with ⟨hh,he⟩ | ⟨hh,he⟩
    · obtain ⟨h₁,h₂,h₃⟩ := Sweep.Arc.mk.inj he
      have hx : x = a.tail := compactIndex_injective n h₁
      have hy : y = a.head := compactIndex_injective n h₂
      subst x
      subst y
      exact ⟨Or.inl (hlim ▸ hh),h₃.trans (hcost.trans (Flow.residualPrice_forward hG hedge).symm)⟩
    · obtain ⟨h₁,h₂,h₃⟩ := Sweep.Arc.mk.inj he
      have hx : x = a.head := compactIndex_injective n h₁
      have hy : y = a.tail := compactIndex_injective n h₂
      subst x
      subst y
      exact ⟨Or.inr hh,h₃.trans ((congrArg Neg.neg hcost).trans (Flow.residualPrice_backward hG hedge).symm)⟩
  · rintro ⟨hres,rfl⟩
    rcases hres with hroom | hpositive
    · have he : edge G x y := by
        classical
        by_contra hn
        simp [capacity,hn] at hroom
      let a := toArc cap (x,y)
      have ha : a ∈ arcs cap (List.finRange n) edges :=
        (arcs_spec G cap (List.finRange n) edges List.mem_finRange hE a).mpr ⟨he,arc_spec G cap he⟩
      refine ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,(mem_residualRow a _ _).mpr (Or.inl ⟨?_,?_⟩)⟩
      · change f.amount x y < (toArc cap (x,y)).limit
        rwa [(arc_spec G cap he).1]
      · change (⟨compactIndex n x,compactIndex n y,Flow.residualPrice G x y⟩ : Sweep.Arc _) =
          ⟨compactIndex n x,compactIndex n y,(toArc cap (x,y)).price⟩
        rw [(arc_spec G cap he).2,Flow.residualPrice_forward hG he]
    · have he := f.edge_of_positive hpositive
      let a := toArc cap (y,x)
      have ha : a ∈ arcs cap (List.finRange n) edges :=
        (arcs_spec G cap (List.finRange n) edges List.mem_finRange hE a).mpr ⟨he,arc_spec G cap he⟩
      refine ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,(mem_residualRow a _ _).mpr (Or.inr ⟨hpositive,?_⟩)⟩
      change (⟨compactIndex n x,compactIndex n y,Flow.residualPrice G x y⟩ : Sweep.Arc _) =
        ⟨compactIndex n x,compactIndex n y,-(toArc cap (y,x)).price⟩
      rw [(arc_spec G cap he).2,Flow.residualPrice_backward hG he]

private def endpoints (a : Sweep.Arc n) : Fin n × Fin n := (a.tail,a.head)

/-- Each residual direction has its own ordered pair. A forward and a
backward row can coincide only if the split DAG has opposite arcs. -/
theorem residualArcs_endpoints_nodup {G : Fin n → Fin n → Prop} {cap value : ℕ}
    (hG : Acyclic G) (f : ChainCoverFlow.Flow G cap value)
    (edges : List (Fin n × Fin n)) (hnd : edges.Nodup)
    (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    ((residualArcs cap edges ((arcs cap (List.finRange n) edges).map
      (fun a => f.amount a.tail a.head))).map endpoints).Nodup := by
  let rows := arcs cap (List.finRange n) edges
  let dirs (a : Arc (Fin n)) := (residualRow a (f.amount a.tail a.head)).map endpoints
  have hbase (a : Arc (Fin n)) (ha : a ∈ rows) : edge G a.tail a.head :=
    ((arcs_spec G cap (List.finRange n) edges List.mem_finRange hE a).mp ha).1
  have hlt (a : Arc (Fin n)) (ha : a ∈ rows) : rank G a.tail < rank G a.head :=
    rank_lt_of_edge hG (hbase a ha)
  have hdir (a : Arc (Fin n)) {x : Fin (4*n+2) × Fin (4*n+2)} (hx : x ∈ dirs a) :
      x = endpoints (forward a) ∨ x = endpoints (backward a) := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rcases (mem_residualRow a _ w).mp hw with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [residualArcs,zip_map_self,List.map_flatMap,List.flatMap_map]
  change (rows.flatMap dirs).Nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    have hne : endpoints (forward a) ≠ endpoints (backward a) :=
      fun h => (ne_of_lt (hlt a ha)) (congrArg (rank G)
        (compactIndex_injective n (congrArg Prod.fst h)))
    unfold dirs residualRow
    split <;> split <;> simp [hne]
  · have hpair := List.pairwise_map.mp
      (arcs_endpoints_nodup cap (List.finRange n) edges (List.nodup_finRange n) hnd)
    apply hpair.imp_of_mem
    intro a b ha hb hne x hx hy
    rcases hdir a hx with hx' | hx' <;> rcases hdir b hy with hy' | hy'
    all_goals
      have hh := hx'.symm.trans hy'
      have h₁ := compactIndex_injective n (congrArg Prod.fst hh)
      have h₂ := compactIndex_injective n (congrArg Prod.snd hh)
    · exact hne (Prod.ext h₁ h₂)
    · have hr := hlt a ha
      change a.tail = b.head at h₁
      change a.head = b.tail at h₂
      rw [h₁,h₂] at hr
      exact (not_lt_of_gt (hlt b hb)) hr
    · have hr := hlt a ha
      change a.head = b.tail at h₁
      change a.tail = b.head at h₂
      rw [h₁,h₂] at hr
      exact (not_lt_of_gt (hlt b hb)) hr
    · exact hne (Prod.ext h₂ h₁)

structure BoundedArc (n : ℕ) where
  arc : Sweep.Arc n
  limit : ℕ

structure Request (n : ℕ) where
  arcs : List (BoundedArc n)
  supply : Vector ℤ n

/-- Outgoing artificial-source rows come first. The artificial source
is the last vertex and the residual indices keep their original ranks. -/
def auxiliaryArcs (r : List (Sweep.Arc n)) : List (BoundedArc (n+1)) :=
  (List.finRange n).map (fun v => ⟨⟨Fin.last n,v.castSucc,0⟩,n⟩) ++
  r.map (fun a => ⟨⟨a.tail.castSucc,a.head.castSucc,a.cost⟩,n⟩)

/-- Net outflow convention: one unit at every demand and their sum
at the artificial source. -/
def auxiliarySupply (n : ℕ) : Vector ℤ (n+1) :=
  Vector.ofFn (fun v => if v = Fin.last n then (n : ℤ) else -1)

theorem auxiliaryArcs_length (r : List (Sweep.Arc n)) :
    (auxiliaryArcs r).length = n+r.length := by simp [auxiliaryArcs]

theorem auxiliaryArc_limit (r : List (Sweep.Arc n)) (a : BoundedArc (n+1))
    (ha : a ∈ auxiliaryArcs r) : a.limit = n := by
  rcases List.mem_append.mp ha with hl | hr
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    rfl

theorem auxiliaryArc_cost_abs_le (r : List (Sweep.Arc n))
    (hcost : ∀ a ∈ r, a.cost.natAbs ≤ 1) (a : BoundedArc (n+1))
    (ha : a ∈ auxiliaryArcs r) : a.arc.cost.natAbs ≤ 1 := by
  rcases List.mem_append.mp ha with hl | hr
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    exact Nat.zero_le _
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact hcost b hb

theorem auxiliaryArcs_endpoints_nodup (r : List (Sweep.Arc n)) (hr : (r.map endpoints).Nodup) :
    ((auxiliaryArcs r).map (fun a => endpoints a.arc)).Nodup := by
  simp only [auxiliaryArcs,List.map_append,List.map_map,Function.comp_def,endpoints]
  apply List.nodup_append'.mpr
  refine ⟨?_,?_,?_⟩
  · exact (List.nodup_finRange n).map (fun a b h => Fin.castSucc_injective n (congrArg Prod.snd h))
  · have he (a b : Fin n × Fin n) (h : (a.1.castSucc,a.2.castSucc) = (b.1.castSucc,b.2.castSucc)) :
        a = b := Prod.ext (Fin.castSucc_injective n (congrArg Prod.fst h))
      (Fin.castSucc_injective n (congrArg Prod.snd h))
    have hm := hr.map he
    simpa only [endpoints,List.map_map,Function.comp_def] using hm
  · intro x hx hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,_,he⟩ := List.mem_map.mp hy
    exact Fin.castSucc_ne_last a.tail (congrArg Prod.fst he)

/-- The packed coordinate equivalence is used only to state and prove
the correspondence with both exact optimum responses. -/
noncomputable def splitEquiv (n : ℕ) : Vertex (Fin n) ≃ Fin (4*n+2) :=
  Equiv.ofBijective _ (compactIndex_bijective n)

/-- The amount order matches the outgoing artificial-source rows followed
by the exact residual rows of the second solver instance. -/
def serializeAuxiliary (r : List (Sweep.Arc n)) (start : Fin n → ℕ)
    (amount : Fin n → Fin n → ℕ) : List ℕ :=
  (List.finRange n).map start ++ r.map (fun a => amount a.tail a.head)

theorem serializeAuxiliary_length (r : List (Sweep.Arc n)) (start : Fin n → ℕ)
    (amount : Fin n → Fin n → ℕ) :
    (serializeAuxiliary r start amount).length = (auxiliaryArcs r).length := by
  simp [serializeAuxiliary,auxiliaryArcs]

private def positiveStarts (n : ℕ) (values : List ℕ) : List (Fin n) :=
  ((List.finRange n).zip (values.take n)).filterMap
    (fun (v,k) => if 0 < k then some v else none)

private def positiveRows (r : List (Sweep.Arc n)) (values : List ℕ) : List (Sweep.Arc n) :=
  (r.zip (values.drop n)).filterMap
    (fun (a,k) => if 0 < k then some a else none)

/-- Decode just the positive-flow support. The sweep uses the residual
costs already present in the generated arc records. -/
def recover (r : List (Sweep.Arc n)) (values : List ℕ) : Vector ℤ n :=
  Sweep.prices (positiveStarts n values) (positiveRows r values)

/-- The exact positive-support sweep, including its attempted additions. -/
def recoveryPricesWithin (r : List (Sweep.Arc n)) (values : List ℕ) (B : ℕ) : Prop :=
  Sweep.priceSweepWithin (positiveStarts n values) (positiveRows r values) B

theorem recovery_prices_within_residual (cap : ℕ) (edges : List (Fin n × Fin n))
    (first second : List ℕ) :
    let r := residualArcs cap edges first
    recoveryPricesWithin r second (4*n+2) ∧
      ∀ i : Fin (4*n+2), ((recover r second)[i.val]).natAbs ≤ 4*n+2 := by
  apply Sweep.priceSweepWithin_of_unit_cost
  intro a ha
  obtain ⟨⟨b,value⟩,hrow,he⟩ := List.mem_filterMap.mp ha
  change (if 0 < value then some b else none) = some a at he
  by_cases h : 0 < value
  · simp only [ite_eq_left h,Option.some.injEq] at he
    subst a
    exact residualArcs_cost_abs_le cap edges first _ (List.of_mem_zip hrow).1
  · simp [h] at he

/-- The same recovery with counts of vertex and support-row visits. -/
def recoverCounted (r : List (Sweep.Arc n)) (values : List ℕ) : Vector ℤ n × Sweep.VisitCounts :=
  Sweep.pricesCounted (positiveStarts n values) (positiveRows r values)

theorem recoverCounted_fst (r : List (Sweep.Arc n)) (values : List ℕ) :
    (recoverCounted r values).1 = recover r values :=
  Sweep.pricesCounted_fst _ _

/-- Keep the recovered vector and count the structural scans outside the
worklist traversal. Take and drop inspect at most the starting segment.
The zip and filter-map charges include materializing their result lists.
Adjacency bucketing, source initialization and the final vector map have
separate row or slot visits. -/
def recoverWithSetupVisits (r : List (Sweep.Arc n)) (values : List ℕ) :
    Vector ℤ n × ℕ :=
  let roots := positiveStarts n values
  let used := positiveRows r values
  let startRows := min n values.length
  let residualRows := min r.length (values.length - n)
  let starts := n+1 + (2*startRows+2) + (2*startRows+2) + (startRows+roots.length+2)
  let support := startRows+1 + (2*residualRows+2) + (residualRows+used.length+2)
  let setup := (2*used.length+n+3) + (roots.length+n+2) + (n+1)
  (Sweep.prices roots used,starts+support+setup)

theorem recoverWithSetupVisits_spec (r : List (Sweep.Arc n)) (values : List ℕ) :
    (recoverWithSetupVisits r values).1 = recover r values ∧
    (recoverWithSetupVisits r values).2 ≤ 12*n+6*r.length+18 := by
  have hRoots : (positiveStarts n values).length ≤ min n values.length := by
    unfold positiveStarts
    refine (List.length_filterMap_le _ _).trans_eq ?_
    simp only [List.length_zip,List.length_finRange,List.length_take]
    omega
  have hRows : (positiveRows r values).length ≤ min r.length (values.length-n) := by
    unfold positiveRows
    exact (List.length_filterMap_le _ _).trans_eq (by simp only [List.length_zip,List.length_drop])
  have hStart := min_le_left n values.length
  have hResidual := min_le_left r.length (values.length-n)
  refine ⟨rfl,?_⟩
  unfold recoverWithSetupVisits
  dsimp only
  omega

private theorem recover_serialize (r : List (Sweep.Arc n)) (start : Fin n → ℕ)
    (amount : Fin n → Fin n → ℕ) :
    recoverCounted r (serializeAuxiliary r start amount) =
      Sweep.pricesCounted ((List.finRange n).filter (fun v => decide (0 < start v)))
        (r.filter (fun a => decide (0 < amount a.tail a.head))) := by
  unfold recoverCounted positiveStarts positiveRows serializeAuxiliary
  have ht : ((List.finRange n).map start).length = n := by simp
  rw [List.take_left' ht,List.drop_left' ht,zip_map_self,zip_map_self]
  have hfilter {α : Type} (l : List α) (a : α → ℕ) :
      l.filterMap (fun v => if 0 < a v then some v else none) =
        l.filter (fun v => decide (0 < a v)) := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      by_cases hv : 0 < a v <;> simp [hv,ih]
  simp [List.filterMap_map,hfilter]

/-- Exact integral responses give accepted prices. The counted sweep
visits at most one vertex per packed index and at most one row per
generated residual arc, including on supports with tight cycles. -/
theorem recoverCounted_of_optima {G : Fin n → Fin n → Prop} {cap value : ℕ}
    (hG : Acyclic G) (f : ChainCoverFlow.Flow G cap value) (hf : f.IsMinCost)
    (g : FlowPriceTransport.Flow f.residual) (hg : g.IsMinCost (ChainCoverFlow.Flow.residualPrice G))
    (edges : List (Fin n × Fin n)) (hnd : edges.Nodup)
    (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    let first := (arcs cap (List.finRange n) edges).map (fun a => f.amount a.tail a.head)
    let rs := residualArcs cap edges first
    let e := splitEquiv n
    let second := serializeAuxiliary rs (fun v => g.start (e.symm v))
      (fun u v => g.amount (e.symm u) (e.symm v))
    let checked := recoverCounted rs second
    SparseCertificate.checkPacked cap value checked.1 edges first = true ∧
      checked.2.vertices ≤ 4*n+2 ∧ checked.2.rows ≤ rs.length := by
  obtain ⟨π,hπ,_,hstart,hedge,hspan⟩ := split_optimum_price_support f hG hf g hg
  let first := (arcs cap (List.finRange n) edges).map (fun a => f.amount a.tail a.head)
  let rs := residualArcs cap edges first
  let e := splitEquiv n
  let starts (v : Fin (4*n+2)) := g.start (e.symm v)
  let amts (u v : Fin (4*n+2)) := g.amount (e.symm u) (e.symm v)
  let q := serializeAuxiliary rs starts amts
  change SparseCertificate.checkPacked cap value (recoverCounted rs q).1 edges first = true ∧
    (recoverCounted rs q).2.vertices ≤ 4*n+2 ∧ (recoverCounted rs q).2.rows ≤ rs.length
  let roots := (List.finRange (4*n+2)).filter (fun v => decide (0 < starts v))
  let used := rs.filter (fun a => decide (0 < amts a.tail a.head))
  have hrs : recoverCounted rs q = Sweep.pricesCounted roots used := recover_serialize rs starts amts
  have hroot (v : Fin (4*n+2)) : v ∈ roots ↔ 0 < starts v := by simp [roots]
  have harr (a : Sweep.Arc (4*n+2)) : a ∈ used ↔ a ∈ rs ∧ 0 < amts a.tail a.head := by simp [used]
  have hres (x y : Vertex (Fin n)) (c : ℤ) :
      (⟨e x,e y,c⟩ : Sweep.Arc _) ∈ rs ↔
        f.residual x y ∧ c = ChainCoverFlow.Flow.residualPrice G x y :=
    mem_residualArcs_iff hG f edges hE x y c
  have hc (a : Sweep.Arc (4*n+2)) (ha : a ∈ rs) :
      a.cost = ChainCoverFlow.Flow.residualPrice G (e.symm a.tail) (e.symm a.head) := by
    have h' : (⟨e (e.symm a.tail),e (e.symm a.head),a.cost⟩ : Sweep.Arc _) ∈ rs := by
      simpa using ha
    exact ((hres _ _ _).mp h').2
  have hedge' {x y : Vertex (Fin n)} (h : 0 < g.amount x y) :
      ∃ c, (⟨e x,e y,c⟩ : Sweep.Arc _) ∈ used := by
    refine ⟨_,(harr _).mpr ⟨(hres _ _ _).mpr ⟨g.allowed x y h,rfl⟩,?_⟩⟩
    simpa [amts] using h
  have hspan' (v : Fin (4*n+2)) : ∃ u ∈ roots,
      Reachable (fun a b => ∃ c, (⟨a,b,c⟩ : Sweep.Arc _) ∈ used) u v := by
    obtain ⟨x,hx,p,hp⟩ := hspan (e.symm v)
    refine ⟨e x,(hroot _).mpr (by simpa [starts] using hx),?_⟩
    have hwalk : Reachable (fun a b => ∃ c, (⟨a,b,c⟩ : Sweep.Arc _) ∈ used)
        (e x) (e (e.symm v)) :=
      ⟨p.map (DirectedMap.hom e e.injective),DirectedMap.allowed_map e e.injective
        (fun _ _ hh => hedge' hh) p hp⟩
    simpa using hwalk
  have hzero (u : Fin (4*n+2)) (hu : u ∈ roots) : π (e.symm u) = 0 :=
    hstart _ ((hroot u).mp hu)
  have htight (a : Sweep.Arc (4*n+2)) (ha : a ∈ used) :
      π (e.symm a.head) = π (e.symm a.tail)+a.cost := by
    rw [hc a ((harr a).mp ha).1]
    exact hedge _ _ ((harr a).mp ha).2
  have heq : (recoverCounted rs q).1 = SparseCertificate.packedPrices π := by
    rw [hrs,Sweep.pricesCounted_fst]
    apply Vector.ext
    intro i hi
    have hp := Sweep.prices_eq roots used (fun v => π (e.symm v)) hzero htight hspan' ⟨i,hi⟩
    exact hp.trans (SparseCertificate.read_packedPrices π ⟨i,hi⟩).symm
  have hwork := Sweep.pricesCounted_budget roots used (fun v => π (e.symm v)) hzero htight
  exact ⟨heq ▸ SparseCertificate.checkPacked_complete f π hπ edges hnd hE,
    hrs.symm ▸ hwork.1,hrs.symm ▸ hwork.2.trans (List.length_filter_le _ _)⟩

/-- Any exact integral responses to the two solver instances give
concrete prices accepted by the existing packed certificate checker. -/
theorem recover_checkPacked {G : Fin n → Fin n → Prop} {cap value : ℕ}
    (hG : Acyclic G) (f : ChainCoverFlow.Flow G cap value) (hf : f.IsMinCost)
    (g : FlowPriceTransport.Flow f.residual) (hg : g.IsMinCost (ChainCoverFlow.Flow.residualPrice G))
    (edges : List (Fin n × Fin n)) (hnd : edges.Nodup)
    (hE : ∀ u v, (u,v) ∈ edges ↔ u ≠ v ∧ G u v) :
    let first := (arcs cap (List.finRange n) edges).map (fun a => f.amount a.tail a.head)
    let rs := residualArcs cap edges first
    let e := splitEquiv n
    let second := serializeAuxiliary rs (fun v => g.start (e.symm v))
      (fun u v => g.amount (e.symm u) (e.symm v))
    SparseCertificate.checkPacked cap value (recover rs second) edges first = true := by
  have h := recoverCounted_of_optima hG f hf g hg edges hnd hE
  simpa only [recoverCounted_fst] using h.1

/-- Generate precisely the residual rows used by the second request.
A residual row creates at most two local darts. Charges include the
tail-recursive zip and flat-map scans and local lists. -/
def residualArcsWithPackingVisits (cap : ℕ) (edges : List (Fin n × Fin n)) (values : List ℕ) :
    List (Sweep.Arc (4*n+2)) × ℕ :=
  let split := packedArcsWithPackingVisits cap edges
  let paired := split.1.zip values
  let support := flatMapWithPackingVisits (fun row => residualRow row.1 row.2) paired
  (support.1,split.2+2*paired.length+2+support.2+8*paired.length)

theorem residualArcsWithPackingVisits_spec (cap : ℕ) (edges : List (Fin n × Fin n)) (values : List ℕ) :
    (residualArcsWithPackingVisits cap edges values).1 = residualArcs cap edges values ∧
      (residualArcsWithPackingVisits cap edges values).2 ≤ 141*n+20*edges.length+32 := by
  let split := arcs cap (List.finRange n) edges
  let paired := split.zip values
  have hSplit := packedArcsWithPackingVisits_spec cap edges
  have hSupport := flatMapWithPackingVisits_spec (fun row => residualRow row.1 row.2) paired
  have hResult : paired.flatMap (fun row => residualRow row.1 row.2) =
      residualArcs cap edges values := rfl
  have hLength : paired.length ≤ edges.length+6*n+1 := by
    simp only [paired,split,List.length_zip,arcs_length,List.length_finRange]
    exact min_le_left _ _
  have hRows : (residualArcs cap edges values).length ≤ 2*paired.length := by
    rw [← hResult]
    generalize paired = pairs
    induction pairs with
    | nil => simp
    | cons row rest ih =>
      have hLocal : (residualRow row.1 row.2).length ≤ 2 := by
        unfold residualRow
        split <;> split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  unfold residualArcsWithPackingVisits
  simp only [hSplit.1,hSplit.2]
  change (flatMapWithPackingVisits (fun row => residualRow row.1 row.2) paired).1 = _ ∧
    45*n+4*edges.length+12+2*paired.length+2+
      (flatMapWithPackingVisits (fun row => residualRow row.1 row.2) paired).2+8*paired.length ≤ _
  rw [hSupport.1,hSupport.2,hResult]
  refine ⟨rfl,?_⟩
  omega

/-- Pack the auxiliary rows, including materializing its artificial
source arcs, both maps, and the left-list append. -/
def auxiliaryArcsWithPackingVisits (r : List (Sweep.Arc n)) : List (BoundedArc (n+1)) × ℕ :=
  (auxiliaryArcs r,5*n+2*r.length+7)

theorem auxiliaryArcsWithPackingVisits_spec (r : List (Sweep.Arc n)) :
    (auxiliaryArcsWithPackingVisits r).1 = auxiliaryArcs r ∧
      (auxiliaryArcsWithPackingVisits r).2 = 5*n+2*r.length+7 := ⟨rfl,rfl⟩

end GreedyShortcuts.ChainCoverFlow.PriceInput
