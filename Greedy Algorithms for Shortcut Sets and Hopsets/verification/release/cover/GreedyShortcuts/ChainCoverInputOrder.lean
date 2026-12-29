import GreedyShortcuts.CanonicalSegments

/-! Topological ordering by a sparse worklist. Repeated edge records
are counted according to their actual multiplicities. -/
namespace GreedyShortcuts.ChainCoverFlow.Topological

open DirectedPaths CanonicalSegments
variable {n : ℕ}

/-- Store the directed arcs in successor lists indexed by their tails. -/
private def recordSuccessor (out : Vector (List (Fin n)) n) (e : Fin n × Fin n) :
    Vector (List (Fin n)) n :=
  let next := e.2 :: out[e.1.val]
  out.set e.1.val next

private def adjacency (edges : List (Fin n × Fin n)) : Vector (List (Fin n)) n :=
  edges.reverse.foldl recordSuccessor (Vector.replicate n [])

private theorem adjacency_cons (e : Fin n × Fin n) (edges : List (Fin n × Fin n)) :
    adjacency (e::edges) = recordSuccessor (adjacency edges) e := by
  simp [adjacency,List.foldl_append]

private theorem adjacency_at (edges : List (Fin n × Fin n)) (u : Fin n) :
    (adjacency edges)[u.val] = edges.filterMap (fun e => if e.1 = u then some e.2 else none) := by
  induction edges with
  | nil => simp [adjacency]
  | cons e es ih =>
    rw [adjacency_cons]
    by_cases h : e.1 = u
    · simp [recordSuccessor,h,ih]
    · have hv : e.1.val ≠ u.val := fun hh => h (Fin.ext hh)
      simp [recordSuccessor,h,hv,ih]

private def addIncoming (deg : Vector ℕ n) (e : Fin n × Fin n) : Vector ℕ n :=
  let next := deg[e.2.val]+1
  deg.set e.2.val next

private def incoming (edges : List (Fin n × Fin n)) : Vector ℕ n :=
  edges.reverse.foldl addIncoming (Vector.replicate n 0)

private theorem incoming_cons (e : Fin n × Fin n) (edges : List (Fin n × Fin n)) :
    incoming (e::edges) = addIncoming (incoming edges) e := by
  simp [incoming,List.foldl_append]

private def remainingIn (edges : List (Fin n × Fin n)) (seen : List (Fin n)) (v : Fin n) : ℕ :=
  edges.countP (fun e => decide (e.1 ∉ seen ∧ e.2 = v))

private theorem incoming_at (edges : List (Fin n × Fin n)) (v : Fin n) :
    (incoming edges)[v.val] = remainingIn edges [] v := by
  induction edges with
  | nil => simp [incoming,remainingIn]
  | cons e es ih =>
    rw [incoming_cons]
    by_cases h : e.2 = v
    · simp [addIncoming,h,ih,remainingIn]
    · have hv : e.2.val ≠ v.val := fun hh => h (Fin.ext hh)
      simp [addIncoming,h,hv,ih,remainingIn]

private theorem remainingIn_pos {edges : List (Fin n × Fin n)} {seen : List (Fin n)} {v : Fin n} :
    0 < remainingIn edges seen v ↔ ∃ u, (u,v) ∈ edges ∧ u ∉ seen := by
  simp only [remainingIn,List.countP_pos_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,w⟩,he,hu,rfl⟩
    exact ⟨u,he,hu⟩
  · rintro ⟨u,he,hu⟩
    exact ⟨(u,v),he,hu,rfl⟩

/-- Removing a tail removes precisely its outgoing occurrences from the
remaining indegrees. Parallel input records are allowed. -/
private theorem remainingIn_cons {edges : List (Fin n × Fin n)} {seen : List (Fin n)}
    {u : Fin n} (hu : u ∉ seen) (v : Fin n) :
    remainingIn edges seen v =
      (adjacency edges)[u.val].count v + remainingIn edges (u::seen) v := by
  simp only [remainingIn,adjacency_at,List.count_filterMap]
  induction edges with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [List.countP_cons,List.mem_cons,not_or,decide_eq_true_eq]
    simp only [List.mem_cons,not_or] at ih
    by_cases ha : a = u
    · subst a
      by_cases hb : b = v
      · subst b
        simp only [hu,not_false_eq_true,true_and,beq_self_eq_true,ite_true,not_true_eq_false,
          false_and,ite_false]
        omega
      · simp only [hu,not_false_eq_true,true_and,hb,ite_false,ite_true,beq_iff_eq,Option.some.injEq,
          false_and,not_true_eq_false]
        omega
    · simp only [ha,ite_false,not_false_eq_true,true_and,beq_iff_eq,reduceCtorEq]
      omega

structure State (n : ℕ) where
  degree : Vector ℕ n
  ready : List (Fin n)
  seen : List (Fin n)

private def release (st : State n) (v : Fin n) : State n :=
  let next := st.degree[v.val]-1
  let ready := if next = 0 then v::st.ready else st.ready
  ⟨st.degree.set v.val next,ready,st.seen⟩

private def releaseAll (st : State n) (neighbors : List (Fin n)) : State n :=
  neighbors.foldl release st

private def choose (out : Vector (List (Fin n)) n) (st : State n)
    (u : Fin n) (rest : List (Fin n)) : State n :=
  let neighbors := out[u.val]
  releaseAll ⟨st.degree,rest,u::st.seen⟩ neighbors

private def start (edges : List (Fin n × Fin n)) : State n :=
  let degree := incoming edges
  let ready := (List.finRange n).filter (fun v => degree[v.val] == 0)
  ⟨degree,ready,[]⟩

private def run (out : Vector (List (Fin n)) n) : ℕ → State n → State n
  | 0, st => st
  | fuel+1, st =>
    match st.ready with
    | [] => st
    | u::rest => run out fuel (choose out st u rest)

/-- Compute a complete topological order or indicate that the worklist
emptied before all vertices were emitted. -/
def order (edges : List (Fin n × Fin n)) : Option (List (Fin n)) :=
  let seen := (run (adjacency edges) n (start edges)).seen
  if seen.length = n then some seen.reverse else none


private def QueueValid (st : State n) : Prop :=
  st.ready.Nodup ∧ ∀ v : Fin n, v ∈ st.ready ↔ v ∉ st.seen ∧ st.degree[v.val] = 0

private theorem release_seen (st : State n) (v : Fin n) : (release st v).seen = st.seen :=
  rfl

private theorem release_degree (st : State n) (v w : Fin n) :
    (release st v).degree[w.val] =
      if w = v then st.degree[w.val]-1 else st.degree[w.val] := by
  by_cases h : w = v
  · subst w
    simp [release]
  · have hv : v.val ≠ w.val := fun hh => h (Fin.ext hh.symm)
    simp [release,h,hv]

private theorem release_valid {st : State n} (hs : QueueValid st)
    {v : Fin n} (hv : v ∉ st.seen) (hpos : 0 < st.degree[v.val]) :
    QueueValid (release st v) := by
  have hno : v ∉ st.ready := fun h => (Nat.ne_of_gt hpos) ((hs.2 v).mp h).2
  have hn {w : Fin n} : w ∉ (release st v).seen ↔ w ∉ st.seen := Iff.rfl
  by_cases hd : st.degree[v.val]-1 = 0
  · have hq : (release st v).ready = v::st.ready := by simp [release,hd]
    refine ⟨hq ▸ List.nodup_cons.mpr ⟨hno,hs.1⟩,?_⟩
    intro w
    rw [hq,release_degree,hn]
    by_cases h : w = v
    · subst w
      simp [hd,hv]
    · simp [List.mem_cons,h,hs.2 w]
  · have hq : (release st v).ready = st.ready := by simp [release,hd]
    refine ⟨hq ▸ hs.1,?_⟩
    intro w
    rw [hq,release_degree,hn]
    by_cases h : w = v
    · subst w
      simp [hd,hno]
    · simp [h,hs.2 w]

/-- The inner sweep preserves the worklist invariant even if the outgoing
list contains repeated destination records. -/
private theorem releaseAll_spec (L : List (Fin n)) (st : State n) (hs : QueueValid st)
    (hunseen : ∀ v ∈ L, v ∉ st.seen) (hcounts : ∀ v, L.count v ≤ st.degree[v.val]) :
    (releaseAll st L).seen = st.seen ∧ QueueValid (releaseAll st L) ∧
      ∀ v, (releaseAll st L).degree[v.val] = st.degree[v.val] - L.count v := by
  induction L generalizing st with
  | nil => exact ⟨rfl,hs,fun _ => by simp [releaseAll]⟩
  | cons v rest ih =>
    have hc := hcounts v
    rw [List.count_cons_self] at hc
    have hp : 0 < st.degree[v.val] := by omega
    let next := release st v
    have hnext : ∀ w, rest.count w ≤ next.degree[w.val] := by
      intro w
      rw [release_degree]
      by_cases hw : w = v
      · subst w
        simp only [ite_true]
        omega
      · simpa only [List.count_cons_of_ne (Ne.symm hw),ite_eq_right hw] using hcounts w
    obtain ⟨hseen,hready,hdegree⟩ := ih next
      (release_valid hs (hunseen v List.mem_cons_self) hp)
      (fun w hw => hunseen w (List.mem_cons_of_mem _ hw)) hnext
    refine ⟨hseen,hready,?_⟩
    intro w
    change (releaseAll next rest).degree[w.val] = st.degree[w.val] - (v::rest).count w
    rw [hdegree,release_degree]
    by_cases hw : w = v
    · subst w
      rw [List.count_cons_self,ite_eq_left rfl]
      omega
    · simp only [List.count_cons_of_ne (Ne.symm hw),ite_eq_right hw]

private structure Valid (edges : List (Fin n × Fin n)) (st : State n) : Prop where
  queue : QueueValid st
  indegree : ∀ v : Fin n, st.degree[v.val] = remainingIn edges st.seen v
  seenNodup : st.seen.Nodup
  seenClosed : ∀ {u v}, (u,v) ∈ edges → v ∈ st.seen → u ∈ st.seen
  seenReverse : st.seen.Pairwise (fun u v => (u,v) ∉ edges)

private theorem start_valid (edges : List (Fin n × Fin n)) : Valid edges (start edges) where
  queue := by
    refine ⟨List.Nodup.filter _ (List.nodup_finRange n),?_⟩
    intro v
    simp [start,List.mem_finRange]
  indegree := incoming_at edges
  seenNodup := List.nodup_nil
  seenClosed := by simp [start]
  seenReverse := List.Pairwise.nil

private theorem choose_valid {edges : List (Fin n × Fin n)} {st : State n}
    (hs : Valid edges st) {u : Fin n} {rest : List (Fin n)}
    (hq : st.ready = u::rest) :
    Valid edges (choose (adjacency edges) st u rest) ∧
      (choose (adjacency edges) st u rest).seen = u::st.seen := by
  have hu : u ∈ st.ready := hq.symm ▸ List.mem_cons_self
  obtain ⟨hus,hud⟩ := (hs.queue.2 u).mp hu
  have hrest : u ∉ rest ∧ rest.Nodup := List.nodup_cons.mp (hq ▸ hs.queue.1)
  have hpred {v : Fin n} (he : (v,u) ∈ edges) : v ∈ st.seen := by
    by_contra hn
    have hp := remainingIn_pos.mpr ⟨v,he,hn⟩
    rw [← hs.indegree u,hud] at hp
    exact (Nat.lt_irrefl 0 hp)
  let next : State n := ⟨st.degree,rest,u::st.seen⟩
  have hn : QueueValid next := by
    refine ⟨hrest.2,?_⟩
    intro v
    have hv := hs.queue.2 v
    rw [hq] at hv
    by_cases he : v = u
    · subst v
      simp [next,hrest.1]
    · simpa [next,List.mem_cons,he] using hv
  have hskip : ∀ v ∈ (adjacency edges)[u.val], v ∉ next.seen := by
    intro v hv
    simp only [adjacency_at,List.mem_filterMap] at hv
    obtain ⟨⟨a,b⟩,hm,he⟩ := hv
    split at he
    · rename_i ha
      simp only [Option.some.injEq] at he
      change a = u at ha
      change b = v at he
      subst a
      subst b
      intro hc
      rcases List.mem_cons.mp hc with hh | hh
      · subst v
        exact hus (hpred hm)
      · exact hus (hs.seenClosed hm hh)
    · contradiction
  have hsize (v : Fin n) : (adjacency edges)[u.val].count v ≤ next.degree[v.val] := by
    change (adjacency edges)[u.val].count v ≤ st.degree[v.val]
    rw [hs.indegree,remainingIn_cons hus]
    exact Nat.le_add_right _ _
  obtain ⟨hm,hqueue,hdegree⟩ := releaseAll_spec _ next hn hskip hsize
  change Valid edges (releaseAll next (adjacency edges)[u.val]) ∧
    (releaseAll next (adjacency edges)[u.val]).seen = u::st.seen
  refine ⟨⟨hqueue,?_,?_,?_,?_⟩,hm⟩
  · intro v
    rw [hdegree,hm]
    change st.degree[v.val] - (adjacency edges)[u.val].count v = remainingIn edges (u::st.seen) v
    rw [hs.indegree,remainingIn_cons hus]
    omega
  · rw [hm]
    exact List.nodup_cons.mpr ⟨hus,hs.seenNodup⟩
  · intro a b he
    rw [hm]
    rintro hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_of_mem _ (hpred he)
    · exact List.mem_cons_of_mem _ (hs.seenClosed he hb)
  · rw [hm]
    apply List.pairwise_cons.mpr
    exact ⟨fun v hv h => hus (hs.seenClosed h hv),hs.seenReverse⟩

private theorem run_valid (edges : List (Fin n × Fin n)) (fuel : ℕ) (st : State n)
    (hs : Valid edges st) : Valid edges (run (adjacency edges) fuel st) := by
  induction fuel generalizing st with
  | zero => exact hs
  | succ fuel ih =>
    rw [run]
    split
    · exact hs
    · exact ih _ (choose_valid hs (by assumption)).1


private theorem hasReady {edges : List (Fin n × Fin n)} {st : State n}
    (hs : Valid edges st) (hG : Acyclic (fun u v => (u,v) ∈ edges))
    (hloop : ∀ u : Fin n, (u,u) ∉ edges)
    (hleft : ∃ v : Fin n, v ∉ st.seen) : st.ready ≠ [] := by
  classical
  let R (u v : Fin n) := u ≠ v ∧ Reachable (fun a b => (a,b) ∈ edges) u v
  let : Std.Irrefl R := ⟨fun _ h => h.1 rfl⟩
  let : IsTrans (Fin n) R := ⟨by
    intro a b c h h'
    refine ⟨?_,reachable_trans h.2 h'.2⟩
    intro he
    subst c
    exact h.1 ((acyclic_iff_reachable_antisymm _).mp hG a b h.2 h'.2)⟩
  have hwell := Finite.wellFounded_of_trans_of_irrefl R
  obtain ⟨v,hv,hmin⟩ := hwell.has_min (s := {v | v ∉ st.seen}) hleft
  have hz : st.degree[v.val] = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [hs.indegree,remainingIn_pos]
    rintro ⟨u,he,hu⟩
    have hne : u ≠ v := by
      rintro rfl
      exact (hloop u) he
    exact hmin u hu ⟨hne,reachable_edge he⟩
  have hm := (hs.queue.2 v).mpr ⟨hv,hz⟩
  rintro he
  rw [he] at hm
  exact List.not_mem_nil hm

private theorem seen_length_le {edges : List (Fin n × Fin n)} {st : State n}
    (hs : Valid edges st) : st.seen.length ≤ n := by
  simpa [List.toFinset_card_of_nodup hs.seenNodup] using Finset.card_le_univ st.seen.toFinset

private theorem complete_of_seen_length {xs : List (Fin n)} (hn : xs.Nodup)
    (hlen : xs.length = n) : ∀ v : Fin n, v ∈ xs := by
  have he : xs.toFinset = Finset.univ := Finset.eq_univ_of_card xs.toFinset
    (by simpa [List.toFinset_card_of_nodup hn] using hlen)
  intro v
  exact List.mem_toFinset.mp (he.symm ▸ Finset.mem_univ v)

private theorem run_full {edges : List (Fin n × Fin n)}
    (hG : Acyclic (fun u v => (u,v) ∈ edges)) (hloop : ∀ u : Fin n, (u,u) ∉ edges)
    (fuel : ℕ) (st : State n) (hs : Valid edges st) (hfuel : n ≤ st.seen.length+fuel) :
    (run (adjacency edges) fuel st).seen.length = n := by
  induction fuel generalizing st with
  | zero =>
    simp only [run,Nat.add_zero] at *
    exact (seen_length_le hs).antisymm hfuel
  | succ fuel ih =>
    rw [run]
    split
    · rename_i h
      have hm (v : Fin n) : v ∈ st.seen := by
        by_contra hv
        exact hasReady hs hG hloop ⟨v,hv⟩ h
      have he : st.seen.toFinset = Finset.univ := by
        ext x
        simp [hm x]
      rw [← List.toFinset_card_of_nodup hs.seenNodup,he,Finset.card_univ,Fintype.card_fin]
    · rename_i u rest h
      obtain ⟨hv,hlen⟩ := choose_valid hs h
      apply ih _ hv
      rw [hlen,List.length_cons]
      omega

/-- Every returned list is a permutation of the compact vertices and
has each edge directed from an earlier to a later position. -/
theorem order_sound {edges : List (Fin n × Fin n)} {xs : List (Fin n)}
    (h : order edges = some xs) :
    xs.Nodup ∧ (∀ v : Fin n, v ∈ xs) ∧ xs.Pairwise (fun u v => (v,u) ∉ edges) := by
  let st := run (adjacency edges) n (start edges)
  have hv : Valid edges st := run_valid edges n _ (start_valid edges)
  change (if st.seen.length = n then some st.seen.reverse else none) = some xs at h
  split at h
  · rename_i hlen
    have he := Option.some.inj h
    subst xs
    exact ⟨List.nodup_reverse.mpr hv.seenNodup,fun v => List.mem_reverse.mpr (complete_of_seen_length hv.seenNodup hlen v),
      List.pairwise_reverse.mpr hv.seenReverse⟩
  · contradiction

/-- For a strict DAG edge list the worklist covers all vertices. An empty
vertex set returns the empty order. -/
theorem order_complete (edges : List (Fin n × Fin n))
    (hG : Acyclic (fun u v => (u,v) ∈ edges)) (hloop : ∀ u : Fin n, (u,u) ∉ edges) :
    ∃ xs, order edges = some xs := by
  have hfuel : n ≤ (start edges).seen.length+n := by simp [start]
  have hlen := run_full hG hloop n _ (start_valid edges) hfuel
  exact ⟨(run (adjacency edges) n (start edges)).seen.reverse,by simp [order,hlen]⟩

private theorem released_at (edges : List (Fin n × Fin n)) (v : Fin n) :
    ((adjacency edges)[v.val].map (fun j => (v,j))) = edges.filter (fun e => e.1 == v) := by
  rw [adjacency_at]
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨a,b⟩
    by_cases h : a = v
    · subst a
      simp [ih]
    · simp [ih,h]

private theorem released_count (edges : List (Fin n × Fin n)) (xs : List (Fin n))
    (e : Fin n × Fin n) :
    (xs.flatMap (fun v => (adjacency edges)[v.val].map (fun j => (v,j)))).count e =
      xs.count e.1 * edges.count e := by
  induction xs with
  | nil => simp
  | cons v rest ih =>
    rw [List.flatMap_cons,List.count_append,released_at,ih]
    by_cases h : e.1 = v
    · subst v
      rw [List.count_filter (by simp),List.count_cons_self,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    · have hnot : e ∉ edges.filter (fun a => a.1 == v) := by
        simp [h]
      rw [List.count_eq_zero_of_not_mem hnot,List.count_cons_of_ne (Ne.symm h),Nat.zero_add]

/-- The outgoing lists traversed in a successful worklist contain each
input occurrence exactly once, including repeated records. This checks
the number of updates of the remaining indegrees. -/
theorem order_edge_visits {edges : List (Fin n × Fin n)} {xs : List (Fin n)}
    (h : order edges = some xs) :
    (xs.flatMap (fun v => (adjacency edges)[v.val].map (fun j => (v,j)))).length = edges.length := by
  obtain ⟨hn,hall,_⟩ := order_sound h
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro e
  rw [released_count,hn.count_of_mem (hall e.1),Nat.one_mul]

/-! Count the structural passes of the topological worklist. Each list
pass charges one visit per dispatch. Array allocations charge one slot
per entry, and each processed vertex has one fixed-cost worklist action. -/

private def chooseWithVisits (out : Vector (List (Fin n)) n) (st : State n)
    (u : Fin n) (rest : List (Fin n)) : State n × ℕ :=
  out[u.val].foldl (fun (value,visits) v => (release value v,visits+1))
    (⟨st.degree,rest,u::st.seen⟩,1)

private theorem chooseWithVisits_spec (out : Vector (List (Fin n)) n) (st : State n)
    (u : Fin n) (rest : List (Fin n)) :
    (chooseWithVisits out st u rest).1 = choose out st u rest ∧
      (chooseWithVisits out st u rest).2 = out[u.val].length+1 := by
  let step := fun (pair : State n × ℕ) v => (release pair.1 v,pair.2+1)
  have hFold (xs : List (Fin n)) (pair : State n × ℕ) :
      (xs.foldl step pair).1 = xs.foldl release pair.1 ∧
        (xs.foldl step pair).2 = pair.2+xs.length := by
    induction xs generalizing pair with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨hResult,hCount⟩ := ih (step pair v)
      simp only [List.foldl_cons,List.length_cons]
      exact ⟨hResult,by rw [hCount]; dsimp only [step]; omega⟩
  exact ⟨(hFold _ _).1,(hFold _ _).2.trans (Nat.add_comm _ _)⟩

private def runWithVisits (out : Vector (List (Fin n)) n) : ℕ → State n → State n × ℕ
  | 0, st => (st,1)
  | fuel+1, st =>
    match st.ready with
    | [] => (st,1)
    | u::rest =>
      let chosen := chooseWithVisits out st u rest
      let later := runWithVisits out fuel chosen.1
      (later.1,later.2+chosen.2+1)

private theorem runWithVisits_fst (out : Vector (List (Fin n)) n) (fuel : ℕ) (st : State n) :
    (runWithVisits out fuel st).1 = run out fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    cases hr : st.ready with
    | nil => simp only [runWithVisits,run,hr]
    | cons u rest => simp only [runWithVisits,run,hr,ih,(chooseWithVisits_spec out st u rest).1]

private def unprocessedRows (edges : List (Fin n × Fin n)) (seen : List (Fin n)) : ℕ :=
  edges.countP (fun e => decide (e.1 ∉ seen))

private theorem unprocessedRows_cons (edges : List (Fin n × Fin n)) (seen : List (Fin n))
    {u : Fin n} (hu : u ∉ seen) :
    unprocessedRows edges seen = (adjacency edges)[u.val].length+unprocessedRows edges (u::seen) := by
  induction edges with
  | nil => simp [unprocessedRows,adjacency]
  | cons e es ih =>
    rcases e with ⟨v,w⟩
    rw [adjacency_cons]
    by_cases hv : v = u
    · subst v
      simp only [unprocessedRows,List.countP_cons,List.mem_cons,true_or,not_true_eq_false,
        decide_false,Bool.false_eq_true,decide_eq_true hu,ite_false,ite_true,recordSuccessor,Vector.getElem_set_self,
        List.length_cons] at ih ⊢
      omega
    · have hval : v.val ≠ u.val := fun hh => hv (Fin.ext hh)
      simp only [unprocessedRows,List.countP_cons,List.mem_cons,hv,hval,false_or,
        recordSuccessor,Vector.getElem_set,ite_false] at ih ⊢
      omega

private theorem runWithVisits_budget (edges : List (Fin n × Fin n)) (fuel : ℕ) (st : State n)
    (hs : Valid edges st) :
    (runWithVisits (adjacency edges) fuel st).2 ≤ 2*fuel+unprocessedRows edges st.seen+1 := by
  induction fuel generalizing st with
  | zero => simp [runWithVisits]
  | succ fuel ih =>
    cases hr : st.ready with
    | nil => simp [runWithVisits,hr]
    | cons u rest =>
      let chosen := choose (adjacency edges) st u rest
      obtain ⟨hv,hSeen⟩ := choose_valid hs hr
      have hu : u ∉ st.seen := ((hs.queue.2 u).1 (hr.symm ▸ List.mem_cons_self)).1
      have hRows := unprocessedRows_cons edges st.seen hu
      have hTail := ih chosen hv
      change chosen.seen = _ at hSeen
      rw [hSeen] at hTail
      obtain ⟨hState,hVisits⟩ := chooseWithVisits_spec (adjacency edges) st u rest
      simp only [runWithVisits,hr,hState,hVisits]
      exact (Nat.add_le_add_right (Nat.add_le_add_right hTail _) _).trans (by omega)

/-- Topological ordering with structural visits for initialization,
neighbor release, worklist processing and the final list. -/
def orderWithVisits (edges : List (Fin n × Fin n)) : Option (List (Fin n)) × ℕ :=
  let after := runWithVisits (adjacency edges) n (start edges)
  let seen := after.1.seen
  let visits := 4*edges.length+4*n+8+after.2+seen.length+2
  if seen.length = n then (some seen.reverse,visits+seen.length+1) else (none,visits)

theorem orderWithVisits_spec (edges : List (Fin n × Fin n)) :
    (orderWithVisits edges).1 = order edges ∧
      (orderWithVisits edges).2 ≤ 5*edges.length+8*n+12 := by
  let final := run (adjacency edges) n (start edges)
  have hSeen : final.seen.length ≤ n := seen_length_le (run_valid edges n _ (start_valid edges))
  have hVisits := runWithVisits_budget edges n _ (start_valid edges)
  have hRows : unprocessedRows edges (start edges).seen ≤ edges.length := List.countP_le_length
  unfold orderWithVisits order
  dsimp only
  rw [runWithVisits_fst]
  by_cases h : final.seen.length = n
  · dsimp only [final] at h hSeen
    simp only [h,ite_true,true_and]
    omega
  · dsimp only [final] at h hSeen
    simp only [h,ite_false,true_and]
    omega

/-! The native implementation uses the same worklist state and transition.
These interfaces expose the facts needed to relate memory and execution
to the already verified ordering function. -/

abbrev WorklistValid (edges : List (Fin n × Fin n)) (st : State n) : Prop := Valid edges st

abbrev initialWorklist (edges : List (Fin n × Fin n)) : State n := start edges

abbrev worklistSuccessors (edges : List (Fin n × Fin n)) (u : Fin n) : List (Fin n) :=
  (adjacency edges)[u.val]

abbrev releaseWorklistNeighbor (st : State n) (v : Fin n) : State n := release st v

abbrev advanceWorklist (edges : List (Fin n × Fin n)) (st : State n)
    (u : Fin n) (rest : List (Fin n)) : State n := choose (adjacency edges) st u rest

abbrev runWorklist (edges : List (Fin n × Fin n)) (fuel : ℕ) (st : State n) : State n :=
  run (adjacency edges) fuel st

abbrev worklistUnprocessed (edges : List (Fin n × Fin n)) (st : State n) : ℕ :=
  unprocessedRows edges st.seen

theorem initialWorklist_valid (edges : List (Fin n × Fin n)) : WorklistValid edges (initialWorklist edges) :=
  start_valid edges

theorem initialWorklist_degree (edges : List (Fin n × Fin n)) (v : Fin n) :
    (initialWorklist edges).degree[v.val] = edges.countP (fun e => e.2 == v) := by
  have hPred : (fun e : Fin n × Fin n => decide (e.2 = v)) = (fun e => e.2 == v) := by
    funext e
    by_cases h : e.2 = v <;> simp [h]
  have h := incoming_at edges v
  simp only [remainingIn,List.not_mem_nil,not_false_eq_true,true_and] at h
  rw [hPred] at h
  exact h

theorem initialWorklist_ready (edges : List (Fin n × Fin n)) :
    (initialWorklist edges).ready = (List.finRange n).filter
      (fun v => (initialWorklist edges).degree[v.val] == 0) := rfl

theorem initialWorklist_seen (edges : List (Fin n × Fin n)) : (initialWorklist edges).seen = [] := rfl

theorem worklistSuccessors_eq (edges : List (Fin n × Fin n)) (u : Fin n) :
    worklistSuccessors edges u = edges.filterMap (fun e => if e.1 = u then some e.2 else none) :=
  adjacency_at edges u

theorem worklistSuccessors_length (edges : List (Fin n × Fin n)) (u : Fin n) :
    (worklistSuccessors edges u).length = edges.countP (fun e => e.1 == u) := by
  rw [← List.length_map (f := fun j => (u,j)),released_at,← List.countP_eq_length_filter]

theorem releaseWorklistNeighbor_degree (st : State n) (v w : Fin n) :
    (releaseWorklistNeighbor st v).degree[w.val] =
      if w = v then st.degree[w.val]-1 else st.degree[w.val] := release_degree st v w

theorem releaseWorklistNeighbor_ready (st : State n) (v : Fin n) :
    (releaseWorklistNeighbor st v).ready =
      if st.degree[v.val]-1 = 0 then v::st.ready else st.ready := rfl

theorem advanceWorklist_eq (edges : List (Fin n × Fin n)) (st : State n)
    (u : Fin n) (rest : List (Fin n)) :
    advanceWorklist edges st u rest = (worklistSuccessors edges u).foldl releaseWorklistNeighbor
      ⟨st.degree,rest,u::st.seen⟩ := rfl

theorem advanceWorklist_valid {edges : List (Fin n × Fin n)} {st : State n}
    (h : WorklistValid edges st) {u : Fin n} {rest : List (Fin n)} (hr : st.ready = u::rest) :
    WorklistValid edges (advanceWorklist edges st u rest) ∧
      (advanceWorklist edges st u rest).seen = u::st.seen := choose_valid h hr

theorem worklist_degree_le {edges : List (Fin n × Fin n)} {st : State n}
    (h : WorklistValid edges st) (v : Fin n) : st.degree[v.val] ≤ edges.length := by
  rw [h.indegree]
  exact List.countP_le_length

theorem worklist_ready_length_le {edges : List (Fin n × Fin n)} {st : State n}
    (h : WorklistValid edges st) : st.ready.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h.queue.1]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem worklist_ready_empty_of_full {edges : List (Fin n × Fin n)} {st : State n}
    (h : WorklistValid edges st) (hs : st.seen.length = n) : st.ready = [] := by
  cases hr : st.ready with
  | nil => rfl
  | cons u rest =>
    have hu : u ∈ st.ready := hr.symm ▸ List.mem_cons_self
    exact (((h.queue.2 u).mp hu).1 (complete_of_seen_length h.seenNodup hs u)).elim

theorem worklistUnprocessed_le (edges : List (Fin n × Fin n)) (st : State n) :
    worklistUnprocessed edges st ≤ edges.length := List.countP_le_length

theorem advanceWorklist_unprocessed {edges : List (Fin n × Fin n)} {st : State n}
    (h : WorklistValid edges st) {u : Fin n} {rest : List (Fin n)} (hr : st.ready = u::rest) :
    worklistUnprocessed edges st = (worklistSuccessors edges u).length+
      worklistUnprocessed edges (advanceWorklist edges st u rest) := by
  have hu : u ∈ st.ready := hr.symm ▸ List.mem_cons_self
  simp only [worklistUnprocessed,(advanceWorklist_valid h hr).2]
  exact unprocessedRows_cons edges st.seen ((h.queue.2 u).mp hu).1

theorem runWorklist_zero (edges : List (Fin n × Fin n)) (st : State n) : runWorklist edges 0 st = st := rfl

theorem runWorklist_succ (edges : List (Fin n × Fin n)) (fuel : ℕ) (st : State n) :
    runWorklist edges (fuel+1) st = match st.ready with
    | [] => st
    | u::rest => runWorklist edges fuel (advanceWorklist edges st u rest) := rfl

theorem order_eq_runWorklist (edges : List (Fin n × Fin n)) :
    let result := runWorklist edges n (initialWorklist edges)
    order edges = if result.seen.length = n then some result.seen.reverse else none := rfl

end GreedyShortcuts.ChainCoverFlow.Topological
