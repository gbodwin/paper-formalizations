import Better.Trial
namespace Better.Matrix
open Delete Finset
variable {n : ℕ} {A : Edges (Fin n)} {M : Array Bool}

/-- The raw input denotes an ordinary loopless undirected graph. -/
def input (es : List (Arc n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑(es.map und).toFinset : Set (Sym2 (Fin n)))

theorem input_eq (es : List (Arc n)) : input es = graph (es.map und).toFinset := by
  ext x y
  rw [input,SimpleGraph.fromEdgeSet_adj]
  exact and_comm

def decode (n : ℕ) (M : Array Bool) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ read M x y = true ∧ read M y x = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem decoded (h : Models M A) : decode n M = graph A := by
  ext x y
  change x ≠ y ∧ read M x y = true ∧ read M y x = true ↔ _
  rw [h.lookup,h.lookup]
  exact ⟨fun p => p.2.1, fun p => ⟨p.ne,p,p.symm⟩⟩

theorem covers (G : SimpleGraph (Fin n)) :
    ∃ es : List (Arc n), input es = G ∧ decode n (load es) = G := by
  classical
  let es := (List.finRange n ×ˢ List.finRange n).filter (fun p => decide (G.Adj p.1 p.2))
  have e : graph (es.map und).toFinset = G := by
    ext x y
    change x ≠ y ∧ s(x,y) ∈ (es.map und).toFinset ↔ G.Adj x y
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨_,⟨u,v⟩,m,eq⟩
      have adj : G.Adj u v := of_decide_eq_true (List.mem_filter.mp m).2
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact adj
      exact adj.symm
    intro adj
    exact ⟨adj.ne,(x,y),List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_finRange _,List.mem_finRange _⟩,decide_eq_true adj⟩,rfl⟩
  exact ⟨es,(input_eq es).trans e,(decoded (load_models es)).trans e⟩

/-- Cell-write cost includes n² initial zeroes. A patch always executes
two in-bounds updates, even when a loop is presented. -/
def prepare (es : List (Arc n)) : Execution :=
  es.foldl (fun st e => {st with table := patch st.table e true, writes := st.writes+2})
    ⟨Array.replicate (n^2) false,[],0,n^2⟩

theorem prepare_eq (es : List (Arc n)) :
    prepare es = ⟨load es,[],0,n^2+2*es.length⟩ := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih =>
    simp only [prepare,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rw [ih]
    simp [load,List.foldl_append]
    ring

/-- Initialize the entire graph, then run a prescribed prefix of the sweep. -/
def runPrefix (es ps pre : List (Arc n)) : Execution :=
  let st := prepare es
  steps st.table ps.dedup st pre

def run (es ps : List (Arc n)) : Execution := runPrefix es ps es

theorem prefix_spec (es ps pre : List (Arc n)) :
    let src := (es.map und).toFinset
    let out := runPrefix es ps pre
    Models out.table (sweep src ps.toFinset src (pre.map und)) ∧
    out.decisions.length = pre.length ∧ out.reads ≤ 2*pre.length*ps.toFinset.card*n^2 ∧
    out.writes = n^2+2*es.length+2*pre.length := by
  have init : Models (prepare es).table (es.map und).toFinset := by
    rw [prepare_eq]; exact load_models es
  obtain ⟨md,len,cost,upd⟩ := steps_spec init init (Finset.Subset.refl _) ps.dedup pre
  rw [List.toFinset_dedup] at md
  have num : ps.dedup.length = ps.toFinset.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup ps),List.toFinset_dedup]
  have rd : (prepare es).reads = 0 := by rw [prepare_eq]
  have ds : (prepare es).decisions.length = 0 := by rw [prepare_eq]; rfl
  have ct : (prepare es).writes = n^2+2*es.length := by rw [prepare_eq]
  rw [ds,zero_add] at len
  rw [num,rd,zero_add] at cost
  rw [ct] at upd
  exact ⟨md,len,cost.trans (by ring_nf; exact le_rfl),upd⟩

theorem after_one (es ps pre : List (Arc n)) (e : Arc n) :
    let out := runPrefix es ps pre
    let next := runPrefix es ps (pre ++ [e])
    let old := decode n out.table
    let candidate := old.deleteEdges {und e}
    let ok := ∀ p ∈ ps.toFinset, candidate.edist p.1 p.2 = old.edist p.1 p.2
    ∃ b : Bool, next.decisions = out.decisions ++ [b] ∧
      (b = true ↔ ok) ∧ decode n next.table = if b then candidate else old := by
  let src := (es.map und).toFinset
  let cur := sweep src ps.toFinset src (pre.map und)
  let after := cur.erase (und e)
  have sub : cur ⊆ src := (sweep_spec (P := ps.toFinset) (Finset.Subset.refl src)
    (fun _ _ => rfl) (pre.map und)).1
  have pres : exactOn src cur ps.toFinset :=
    (sweep_spec (P := ps.toFinset) (Finset.Subset.refl src) (fun _ _ => rfl) (pre.map und)).2.1
  have init : Models (prepare es).table src := by rw [prepare_eq]; exact load_models es
  have curM : Models (runPrefix es ps pre).table cur := (prefix_spec es ps pre).1
  have stepEq : runPrefix es ps (pre ++ [e]) =
      step (prepare es).table ps.dedup (runPrefix es ps pre) e := by
    simp [runPrefix,steps,List.foldl_append]
  obtain ⟨md,log,_,_⟩ := step_spec init curM sub ps.dedup e
  rw [List.toFinset_dedup,← stepEq] at md log
  let test := passes src after ps.toFinset
  have del : graph after = (graph cur).deleteEdges {und e} := by
    ext u v
    exact ((dropEdge curM e).lookup u v).symm.trans (erase_semantics curM e u v)
  refine ⟨test,log,?_,?_⟩
  · rw [decoded curM,← del,passes_iff ((erase_subset _ _).trans sub)]
    exact ⟨fun ok p hp => (ok _ hp).trans (pres _ hp).symm,
      fun ok p hp => (ok _ hp).trans (pres _ hp)⟩
  rw [decoded curM,← del,decoded md]
  exact apply_ite graph _ _ _

/-- Semantic refinement of the previous finite-set implementation,
including all ordered input presentations and all ordered demand sets. -/
theorem implementation (es ps : List (Arc n)) :
    let out := run es ps
    let A := output (es.map und) ps.toFinset
    out.table.size = n^2 ∧
    (∀ x y : Fin n, read out.table x y = true ↔ x ≠ y ∧ s(x,y) ∈ A) ∧
    decode n out.table = graph A ∧ out.decisions.length = es.length ∧
    out.reads ≤ 2*es.length*ps.toFinset.card*n^2 ∧ out.writes = n^2+4*es.length := by
  obtain ⟨h,len,rd,wr⟩ := prefix_spec es ps es
  exact ⟨h.size,h.lookup,decoded h,len,rd,wr.trans (by ring)⟩

theorem preserved (es ps : List (Arc n)) :
    let G := input es
    let H := decode n (run es ps).table
    H ≤ G ∧ (∀ p ∈ ps.toFinset, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
    (∀ J ≤ H, (∀ p ∈ ps.toFinset, J.edist p.1 p.2 = H.edist p.1 p.2) → J = H) := by
  dsimp only
  rw [input_eq,(implementation es ps).2.2.1]
  obtain ⟨sub,dist,uniq,_⟩ := result (es.map und) ps.toFinset
  exact ⟨sub,dist,uniq⟩

/-- Page 3, with the extremal quantity expressed by any uniform upper
bound on the size of an exact preserver for this same demand set. -/
theorem transfer (es ps : List (Arc n)) (k : ℕ)
    (boundK : ∀ G : SimpleGraph (Fin n), ∃ H ≤ G,
      (∀ p ∈ ps.toFinset, H.edist p.1 p.2 = G.edist p.1 p.2) ∧ H.edgeSet.ncard ≤ k) :
    (decode n (run es ps).table).edgeSet.ncard ≤ k := by
  obtain ⟨J,le,eq,size⟩ := boundK (decode n (run es ps).table)
  rwa [(preserved es ps).2.2 J le eq] at size
end Better.Matrix
