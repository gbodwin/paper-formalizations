import GreedyShortcuts.ChainCoverFlowPriceTransport

/-! Recover vertex prices by walking the positive-flow support. Each
vertex is queued only on first discovery, including when the support
contains zero-cost cycles. -/
namespace GreedyShortcuts.FlowPriceTransport.Sweep

open DirectedPaths Finset
open LinearDistancePreservers.ConsistentTiebreaking

structure Arc (n : ℕ) where
  tail : Fin n
  head : Fin n
  cost : ℤ
  deriving DecidableEq

variable {n : ℕ}

private def addArc (out : Vector (List (Fin n × ℤ)) n) (a : Arc n) :
    Vector (List (Fin n × ℤ)) n :=
  let row := (a.head,a.cost)::out[a.tail.val]
  out.set a.tail.val row

private def adjacency (arcs : List (Arc n)) : Vector (List (Fin n × ℤ)) n :=
  arcs.reverse.foldl addArc (Vector.replicate n [])

private theorem adjacency_at (arcs : List (Arc n)) (u : Fin n) :
    (adjacency arcs)[u.val] = arcs.filterMap (fun a =>
      if a.tail = u then some (a.head,a.cost) else none) := by
  induction arcs with
  | nil => simp [adjacency]
  | cons a as ih =>
    have he : adjacency (a::as) = addArc (adjacency as) a := by
      simp [adjacency,List.foldl_append]
    rw [he]
    by_cases h : a.tail = u
    · simp [addArc,h,ih]
    · have hv : a.tail.val ≠ u.val := fun hh => h (Fin.ext hh)
      simp [addArc,h,hv,ih]

private theorem adjacency_tight (arcs : List (Arc n)) (π : Fin n → ℤ)
    (he : ∀ a ∈ arcs, π a.head = π a.tail + a.cost)
    (u : Fin n) (a : Fin n × ℤ) (ha : a ∈ (adjacency arcs)[u.val]) :
    π u+a.2 = π a.1 := by
  rw [adjacency_at] at ha
  obtain ⟨c,hc,hh⟩ := List.mem_filterMap.mp ha
  split at hh
  next ht =>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Option.some.inj hh)
    exact ht ▸ h₁ ▸ h₂ ▸ (he c hc).symm
  next => simp at hh

private structure State (n : ℕ) where
  values : Vector (Option ℤ) n
  pending : List (Fin n)

private def enqueue (st : State n) (v : Fin n) (value : ℤ) : State n :=
  if st.values[v.val].isSome then st
  else ⟨st.values.set v.val (some value),v::st.pending⟩

private def init (sources : List (Fin n)) : State n :=
  sources.foldl (fun st v => enqueue st v 0) ⟨Vector.replicate n none,[]⟩

private def visit (out : Vector (List (Fin n × ℤ)) n) (st : State n)
    (u : Fin n) (rest : List (Fin n)) : State n :=
  let value := st.values[u.val].getD 0
  let row := out[u.val]
  row.foldl (fun st a => enqueue st a.1 (value+a.2)) ⟨st.values,rest⟩

private def run (out : Vector (List (Fin n × ℤ)) n) : ℕ → State n → State n
  | 0, st => st
  | fuel+1, st =>
    match st.pending with
    | [] => st
    | u::rest => run out fuel (visit out st u rest)

/-- Store the first price found for each vertex in the support search.
On a spanning tight support, the default for an absent vertex is unused. -/
def prices (sources : List (Fin n)) (arcs : List (Arc n)) : Vector ℤ n :=
  ((run (adjacency arcs) n (init sources)).values.map (fun p => p.getD 0))

private def State.pricesWithin (st : State n) (bound : ℕ) : Prop :=
  ∀ u : Fin n, (st.values[u.val].getD 0).natAbs ≤ bound

private theorem enqueue_pricesWithin {st : State n} {bound : ℕ} (h : st.pricesWithin bound)
    (u : Fin n) (price : ℤ) (hPrice : price.natAbs ≤ bound) :
    (enqueue st u price).pricesWithin bound := by
  unfold enqueue
  split
  · exact h
  · intro v
    by_cases he : v.val = u.val
    · simpa [he] using hPrice
    · simpa [Ne.symm he] using h v

private theorem enqueue_fold_pricesWithin {α : Type*} (items : List α)
    (vertex : α → Fin n) (offer : α → ℤ) {bound : ℕ}
    (hOffers : ∀ x ∈ items, (offer x).natAbs ≤ bound) (st : State n) (h : st.pricesWithin bound) :
    (items.foldl (fun s x => enqueue s (vertex x) (offer x)) st).pricesWithin bound := by
  induction items generalizing st with
  | nil => exact h
  | cons x xs ih =>
    exact ih (fun a ha => hOffers a (List.mem_cons_of_mem _ ha)) _
      (enqueue_pricesWithin h _ _ (hOffers x List.mem_cons_self))

private theorem init_pricesWithin (sources : List (Fin n)) : (init sources).pricesWithin 0 := by
  exact enqueue_fold_pricesWithin sources id (fun _ => 0) (by simp) _ (by
    intro u
    simp)

private def runPricesWithin (out : Vector (List (Fin n × ℤ)) n) (bound : ℕ) :
    ℕ → State n → Prop
  | 0, st => st.pricesWithin bound
  | fuel+1, st => st.pricesWithin bound ∧
    match st.pending with
    | [] => True
    | u::rest =>
      (∀ a ∈ out[u.val], (st.values[u.val].getD 0 + a.2).natAbs ≤ bound) ∧
      runPricesWithin out bound fuel (visit out st u rest)

private theorem runPricesWithin_of_costs (out : Vector (List (Fin n × ℤ)) n)
    (hCosts : ∀ u : Fin n, ∀ a ∈ out[u.val], a.2.natAbs ≤ 1)
    (fuel : ℕ) (st : State n) (bound : ℕ) (h : st.pricesWithin bound) :
    runPricesWithin out (bound+fuel) fuel st := by
  induction fuel generalizing st bound with
  | zero => exact h
  | succ fuel ih =>
    unfold runPricesWithin
    refine ⟨fun u => (h u).trans (Nat.le_add_right _ _),?_⟩
    cases hp : st.pending with
    | nil => trivial
    | cons u rest =>
      have hOffers (a : Fin n × ℤ) (ha : a ∈ out[u.val]) :
          (st.values[u.val].getD 0 + a.2).natAbs ≤ bound+1 :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h u) (hCosts u a ha))
      have hVisit : (visit out st u rest).pricesWithin (bound+1) := by
        exact enqueue_fold_pricesWithin out[u.val] Prod.fst
          (fun a => st.values[u.val].getD 0 + a.2) hOffers _
          (fun v => (h v).trans (Nat.le_succ _))
      refine ⟨fun a ha => (hOffers a ha).trans (by omega),?_⟩
      simpa only [Nat.add_right_comm bound 1 fuel, Nat.add_assoc] using
        ih (visit out st u rest) (bound+1) hVisit

private theorem runPricesWithin_final (out : Vector (List (Fin n × ℤ)) n) (bound : ℕ)
    (fuel : ℕ) (st : State n) (h : runPricesWithin out bound fuel st) :
    (run out fuel st).pricesWithin bound := by
  induction fuel generalizing st with
  | zero => exact h
  | succ fuel ih =>
    cases hp : st.pending with
    | nil => simpa only [run,hp] using h.1
    | cons u rest =>
      have hNext := h.2
      rw [hp] at hNext
      simpa only [run,hp] using ih _ hNext.2

/-- The literal sweep starts at zero and tries a price only by adding a
supported row cost to a stored one. This records a bound for each stored
price and each such addition, including additions at already found heads. -/
def priceSweepWithin (sources : List (Fin n)) (arcs : List (Arc n)) (bound : ℕ) : Prop :=
  runPricesWithin (adjacency arcs) bound n (init sources)

theorem priceSweepWithin_of_unit_cost (sources : List (Fin n)) (arcs : List (Arc n))
    (hCosts : ∀ a ∈ arcs, a.cost.natAbs ≤ 1) :
    priceSweepWithin sources arcs n ∧ ∀ u : Fin n, ((prices sources arcs)[u.val]).natAbs ≤ n := by
  have hAdj (u : Fin n) (a : Fin n × ℤ) (ha : a ∈ (adjacency arcs)[u.val]) :
      a.2.natAbs ≤ 1 := by
    rw [adjacency_at] at ha
    obtain ⟨r,hr,hrEq⟩ := List.mem_filterMap.mp ha
    split at hrEq
    · cases hrEq
      exact hCosts r hr
    · simp at hrEq
  have hRun := runPricesWithin_of_costs _ hAdj n (init sources) 0 (init_pricesWithin sources)
  have hWithin : priceSweepWithin sources arcs n := by
    simpa only [priceSweepWithin, Nat.zero_add] using hRun
  refine ⟨hWithin, fun u => ?_⟩
  have hFinal := runPricesWithin_final _ n n (init sources) hWithin u
  simpa only [prices, Vector.getElem_map] using hFinal

private def found (st : State n) (v : Fin n) : Prop :=
  st.values[v.val].isSome = true

private structure Ready (π : Fin n → ℤ) (done : Finset (Fin n)) (st : State n) : Prop where
  nodup : st.pending.Nodup
  disjoint : ∀ v ∈ st.pending, v ∉ done
  found_iff : ∀ v, found st v ↔ v ∈ done ∨ v ∈ st.pending
  correct : ∀ v, found st v → st.values[v.val] = some (π v)

private theorem enqueue_ready {π : Fin n → ℤ} {done : Finset (Fin n)} {st : State n}
    (h : Ready π done st) (v : Fin n) (value : ℤ) (hv : value = π v) :
    Ready π done (enqueue st v value) ∧
    (∀ w, found st w → found (enqueue st v value) w) ∧ found (enqueue st v value) v := by
  by_cases hs : found st v
  · have he : enqueue st v value = st := ite_eq_left hs
    rw [he]
    exact ⟨h,fun _ hw => hw,hs⟩
  · have he : enqueue st v value = ⟨st.values.set v.val (some value),v::st.pending⟩ :=
      ite_eq_right hs
    have hd : v ∉ done := fun hm => hs ((h.found_iff v).mpr (Or.inl hm))
    have hq : v ∉ st.pending := fun hm => hs ((h.found_iff v).mpr (Or.inr hm))
    have hset (w : Fin n) :
        (st.values.set v.val (some value))[w.val] =
          if w = v then some value else st.values[w.val] := by
      by_cases hw : w = v
      · subst w
        simp
      · have hne : v.val ≠ w.val := fun hval => hw (Fin.ext hval.symm)
        simp [hw,hne]
    rw [he]
    refine ⟨⟨List.nodup_cons.mpr ⟨hq,h.nodup⟩,?_,?_,?_⟩,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hd
      · exact h.disjoint w hw
    · intro w
      change ((st.values.set v.val (some value))[w.val]).isSome = true ↔
        w ∈ done ∨ w ∈ v::st.pending
      rw [hset]
      by_cases hw : w = v
      · simp [hw]
      · simpa [hw,found] using h.found_iff w
    · intro w hw
      change ((st.values.set v.val (some value))[w.val]).isSome = true at hw
      change (st.values.set v.val (some value))[w.val] = some (π w)
      rw [hset] at hw ⊢
      by_cases hn : w = v
      · simp [hn,hv]
      · exact (ite_eq_right hn ▸ h.correct w (by simpa [hn,found] using hw))
    · intro w hw
      change ((st.values.set v.val (some value))[w.val]).isSome = true
      rw [hset]
      by_cases hn : w = v <;> simp [hn,show st.values[w.val].isSome = true from hw]
    · change ((st.values.set v.val (some value))[v.val]).isSome = true
      simp

private theorem enqueue_all {α : Type*} {π : Fin n → ℤ} {done : Finset (Fin n)}
    (items : List α) (head : α → Fin n) (cost : α → ℤ) (st : State n)
    (h : Ready π done st) (ht : ∀ a ∈ items, cost a = π (head a)) :
    let out := items.foldl (fun st a => enqueue st (head a) (cost a)) st
    Ready π done out ∧ (∀ w, found st w → found out w) ∧
      ∀ a ∈ items, found out (head a) := by
  induction items generalizing st with
  | nil => exact ⟨h,fun _ hw => hw,by simp⟩
  | cons a as ih =>
    obtain ⟨ha,hm,hf⟩ := enqueue_ready h (head a) (cost a) (ht a List.mem_cons_self)
    obtain ⟨hrest,hmrest,hfr⟩ := ih _ ha (fun b hb => ht b (List.mem_cons_of_mem _ hb))
    refine ⟨hrest,fun w hw => hmrest w (hm w hw),?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmrest _ hf
    · exact hfr b hb

private def Closed (out : Vector (List (Fin n × ℤ)) n) (done : Finset (Fin n))
    (st : State n) : Prop :=
  ∀ u ∈ done, ∀ a ∈ out[u.val], found st a.1

private theorem init_ready (sources : List (Fin n)) (π : Fin n → ℤ)
    (hs : ∀ u ∈ sources, π u = 0) :
    Ready π ∅ (init sources) ∧ ∀ u ∈ sources, found (init sources) u := by
  let start : State n := ⟨Vector.replicate n none,[]⟩
  have hstart : Ready π ∅ start :=
    ⟨by simp [start],by simp [start],by simp [found,start],by simp [found,start]⟩
  obtain ⟨hi,_,hsource⟩ := enqueue_all sources id (fun _ => 0) start hstart
    (fun u hu => (hs u hu).symm)
  exact ⟨hi,hsource⟩

private theorem visit_ready {π : Fin n → ℤ} (out : Vector (List (Fin n × ℤ)) n)
    (ht : ∀ u : Fin n, ∀ a ∈ out[u.val], π u+a.2 = π a.1)
    {done : Finset (Fin n)} {st : State n} (h : Ready π done st) (hc : Closed out done st)
    {u : Fin n} {rest : List (Fin n)} (hr : st.pending = u::rest) :
    let next := visit out st u rest
    u ∉ done ∧ Ready π (insert u done) next ∧ Closed out (insert u done) next ∧
      ∀ w, found st w → found next w := by
  classical
  have hu : u ∈ st.pending := hr ▸ List.mem_cons_self
  have hun := h.disjoint u hu
  have hnon := List.nodup_cons.mp (hr ▸ h.nodup)
  have hprice := h.correct u ((h.found_iff u).mpr (Or.inr hu))
  have hpre : Ready π (insert u done) ⟨st.values,rest⟩ := by
    refine ⟨hnon.2,?_,?_,h.correct⟩
    · intro v hv hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnon.1 hv
      · exact h.disjoint v (hr.symm ▸ List.mem_cons_of_mem u hv) hm
    · intro v
      change found st v ↔ v ∈ insert u done ∨ v ∈ rest
      rw [h.found_iff,hr,List.mem_cons,Finset.mem_insert]
      tauto
  obtain ⟨hready,hmono,harc⟩ := enqueue_all out[u.val] Prod.fst (fun a => π u+a.2)
    ⟨st.values,rest⟩ hpre (ht u)
  simp only [visit,hprice,Option.getD_some]
  refine ⟨hun,hready,?_,hmono⟩
  intro v hv a ha
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact harc a ha
  · exact hmono _ (hc v hv a ha)

private theorem run_finished {π : Fin n → ℤ} (out : Vector (List (Fin n × ℤ)) n)
    (ht : ∀ u : Fin n, ∀ a ∈ out[u.val], π u+a.2 = π a.1)
    (fuel : ℕ) {st : State n} {done : Finset (Fin n)} (h : Ready π done st)
    (hc : Closed out done st) (hf : n ≤ done.card+fuel) :
    let next := run out fuel st
    ∃ final : Finset (Fin n), Ready π final next ∧ Closed out final next ∧ next.pending = [] ∧
      ∀ w, found st w → found next w := by
  classical
  induction fuel generalizing st done with
  | zero =>
    have hall : done = univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hf)
    have hnil : st.pending = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      exact h.disjoint v hv (hall ▸ Finset.mem_univ v)
    exact ⟨done,h,hc,hnil,fun _ hw => hw⟩
  | succ fuel ih =>
    cases e : st.pending with
    | nil =>
      have he : run out (fuel+1) st = st := by simp [run,e]
      rw [he]
      exact ⟨done,h,hc,e,fun _ hw => hw⟩
    | cons u rest =>
      obtain ⟨hn,hr,hc',hkeep⟩ := visit_ready out ht h hc e
      have hbound : n ≤ (insert u done).card+fuel := by
        rw [Finset.card_insert_of_notMem hn]
        omega
      have he : run out (fuel+1) st = run out fuel (visit out st u rest) := by simp [run,e]
      rw [he]
      obtain ⟨final,hr',hc'',hnil,hkeep'⟩ := ih hr hc' hbound
      exact ⟨final,hr',hc'',hnil,fun w hw => hkeep' w (hkeep w hw)⟩

/-- The literal sweep recovers the given prices from any spanning tight
support. Neither path lengths nor a topological order of that support
are required. -/
theorem prices_eq (sources : List (Fin n)) (arcs : List (Arc n)) (π : Fin n → ℤ)
    (hs : ∀ u ∈ sources, π u = 0)
    (he : ∀ a ∈ arcs, π a.head = π a.tail + a.cost)
    (hr : ∀ v, ∃ u ∈ sources, Reachable (fun a b => ∃ c, (⟨a,b,c⟩ : Arc n) ∈ arcs) u v)
    (v : Fin n) :
    (prices sources arcs)[v.val] = π v := by
  obtain ⟨hi,hsource⟩ := init_ready sources π hs
  let st := run (adjacency arcs) n (init sources)
  obtain ⟨seen,hs',hc,hn,hkeep⟩ := run_finished (adjacency arcs) (adjacency_tight arcs π he) n hi
    (by simp [Closed]) (by simp)
  have closed {a b : Fin n} (ha : found st a)
      (hab : ∃ c, (⟨a,b,c⟩ : Arc n) ∈ arcs) : found st b := by
    have hm : a ∈ seen := ((hs'.found_iff a).mp ha).resolve_right (by rw [hn];simp)
    obtain ⟨c,he⟩ := hab
    have hmem : (b,c) ∈ (adjacency arcs)[a.val] := by
      rw [adjacency_at]
      exact List.mem_filterMap.mpr ⟨⟨a,b,c⟩,he,by simp⟩
    exact hc a hm (b,c) hmem
  have along {u v : Fin n} (p : DWalk u v)
      (h : Allowed (fun a b => ∃ c, (⟨a,b,c⟩ : Arc n) ∈ arcs) p) (hu : found st u) :
      found st v := by
    induction p with
    | nil => exact hu
    | @cons a b _ ht p ih =>
      obtain ⟨he,hp⟩ := (allowed_cons _ ht p).mp h
      exact ih hp (closed hu he)
  obtain ⟨u,hu,⟨p,hp⟩⟩ := hr v
  have hu' : found (init sources) u := hsource u hu
  have hv := hs'.correct v (along p hp (hkeep u hu'))
  simp [prices,hv]

structure VisitCounts where
  vertices : ℕ
  rows : ℕ

private def runCounted (out : Vector (List (Fin n × ℤ)) n) :
    ℕ → State n → State n × VisitCounts
  | 0, st => (st,⟨0,0⟩)
  | fuel+1, st =>
    match st.pending with
    | [] => (st,⟨0,0⟩)
    | u::rest =>
      let (final,counts) := runCounted out fuel (visit out st u rest)
      (final,⟨counts.vertices+1,counts.rows+out[u.val].length⟩)

private theorem runCounted_state (out : Vector (List (Fin n × ℤ)) n)
    (fuel : ℕ) (st : State n) :
    (runCounted out fuel st).1 = run out fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    cases h : st.pending with
    | nil => simp [runCounted,run,h]
    | cons u rest =>
      simpa only [runCounted,run,h] using ih (visit out st u rest)

private theorem adjacency_row_sum (arcs : List (Arc n)) :
    (∑ u : Fin n, (adjacency arcs)[u.val].length) = arcs.length := by
  classical
  induction arcs with
  | nil => simp [adjacency]
  | cons a arcs ih =>
    have h (u : Fin n) : (adjacency (a::arcs))[u.val].length =
        (adjacency arcs)[u.val].length + if u = a.tail then 1 else 0 := by
      rw [adjacency_at,adjacency_at]
      by_cases he : u = a.tail <;> simp [he,eq_comm]
    simp only [h,Finset.sum_add_distrib,ih,List.length_cons]
    simp

private theorem runCounted_budget {π : Fin n → ℤ} (out : Vector (List (Fin n × ℤ)) n)
    (ht : ∀ u : Fin n, ∀ a ∈ out[u.val], π u+a.2 = π a.1)
    (fuel : ℕ) {st : State n} {done : Finset (Fin n)} (h : Ready π done st)
    (hc : Closed out done st) :
    let counts := (runCounted out fuel st).2
    counts.vertices+done.card ≤ n ∧
      counts.rows+(∑ u ∈ done, out[u.val].length) ≤ ∑ u : Fin n, out[u.val].length := by
  classical
  have hbase (done : Finset (Fin n)) : done.card ≤ n ∧
      (∑ u ∈ done, out[u.val].length) ≤ ∑ u : Fin n, out[u.val].length :=
    ⟨by simpa using Finset.card_le_univ done,
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)⟩
  induction fuel generalizing st done with
  | zero => simpa [runCounted] using hbase done
  | succ fuel ih =>
    cases hp : st.pending with
    | nil => simpa [runCounted,hp] using hbase done
    | cons u rest =>
      obtain ⟨hn,hready,hclosed,_⟩ := visit_ready out ht h hc hp
      have hb := ih hready hclosed
      dsimp only at hb ⊢
      rw [Finset.card_insert_of_notMem hn,Finset.sum_insert hn] at hb
      simp only [runCounted,hp]
      obtain ⟨hV,hA⟩ := hb
      exact ⟨by omega,by omega⟩

/-- Count the vertex visits and the outgoing support rows read by the
literal price-recovery sweep. Initialization and final projection are
separate scans of the source list and of the indexed price array. -/
def pricesCounted (sources : List (Fin n)) (arcs : List (Arc n)) : Vector ℤ n × VisitCounts :=
  let (st,counts) := runCounted (adjacency arcs) n (init sources)
  (st.values.map (fun p => p.getD 0),counts)

theorem pricesCounted_fst (sources : List (Fin n)) (arcs : List (Arc n)) :
    (pricesCounted sources arcs).1 = prices sources arcs := by
  simp only [pricesCounted,prices,runCounted_state]

/-- On the tight support of an optimum response, every packed vertex
is visited at most once and each supplied support row is read at most once. -/
theorem pricesCounted_budget (sources : List (Fin n)) (arcs : List (Arc n)) (π : Fin n → ℤ)
    (hs : ∀ u ∈ sources, π u = 0)
    (he : ∀ a ∈ arcs, π a.head = π a.tail + a.cost) :
    (pricesCounted sources arcs).2.vertices ≤ n ∧
      (pricesCounted sources arcs).2.rows ≤ arcs.length := by
  have hb := runCounted_budget (adjacency arcs) (adjacency_tight arcs π he) n
    (init_ready sources π hs).1 (by simp [Closed])
  simpa only [pricesCounted,Finset.card_empty,Nat.add_zero,Finset.sum_empty,adjacency_row_sum] using hb

end GreedyShortcuts.FlowPriceTransport.Sweep
