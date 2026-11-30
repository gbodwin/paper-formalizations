import DirectedFlowCutGap.EdgeFactorDegreeOrder
import Mathlib.Data.List.Sublists

/-! Generate loopless graph supports row by row. The previous row's
outdegree sets the minimum for the next row. -/
namespace DirectedFlowCutGap.EdgeFactorOrderedGeneration

open BinaryFractionalWalkOracle (Adjacency graph)
open EdgeFactorDegreeOrder (outDegree)
open RationalEdgeFactorRegions (Edge)

private def targets {n : ℕ} (source : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun target => decide (target ≠ source)

private def supports {n : ℕ} : List (Fin n) → ℕ → List (List (Edge n))
  | [],_ => [[]]
  | source::rest,floor =>
    let allowed := targets source
    (List.range' floor (allowed.length+1-floor)).flatMap fun degree =>
      (allowed.sublistsLen degree).flatMap fun chosen =>
        (supports rest degree).map fun later => (chosen.map fun target => (source,target)) ++ later

def edgeLists (n : ℕ) : List (List (Edge n)) := supports (List.finRange n) 0

private def actualTargets {n : ℕ} (A : Adjacency n) (source : Fin n) : List (Fin n) :=
  (targets source).filter fun target => A[source.val][target.val]

private theorem mem_actualTargets {n : ℕ} (A : Adjacency n) (source target : Fin n)
    (loopless : ∀ v, ¬(graph A).Adj v v) :
    target ∈ actualTargets A source ↔ (graph A).Adj source target := by
  simp only [actualTargets,targets,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  refine ⟨And.right,fun edge => ⟨?_,edge⟩⟩
  intro equal
  subst target
  exact loopless source edge

private theorem actual_degree {n : ℕ} (A : Adjacency n) (source : Fin n)
    (loopless : ∀ v, ¬(graph A).Adj v v) :
    (actualTargets A source).length = outDegree A source := by
  have same : (actualTargets A source).toFinset =
      Finset.univ.filter (fun v : Fin n => A[source.val][v.val]) := by
    ext target
    simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    exact mem_actualTargets A source target loopless
  have nodup : (actualTargets A source).Nodup := ((List.nodup_finRange n).filter _).filter _
  rw [outDegree,←same,List.toFinset_card_of_nodup nodup]

private def actualSupport {n : ℕ} (A : Adjacency n) (sources : List (Fin n)) : List (Edge n) :=
  sources.flatMap fun source => (actualTargets A source).map fun target => (source,target)

private theorem actualSupport_listed {n : ℕ} (A : Adjacency n) (sources : List (Fin n))
    (loopless : ∀ v, ¬(graph A).Adj v v) (monotone : Monotone (outDegree A))
    (ordered : sources.Pairwise (· ≤ ·)) (floor : ℕ) (above : ∀ v ∈ sources, floor ≤ outDegree A v) :
    actualSupport A sources ∈ supports sources floor := by
  induction sources generalizing floor with
  | nil => simp [actualSupport,supports]
  | cons source sources ih =>
    let degree := outDegree A source
    have sublist : List.Sublist (actualTargets A source) (targets source) := List.filter_sublist
    have chosen := actual_degree A source loopless
    have card : degree ≤ (targets source).length := by
      change outDegree A source ≤ (targets source).length
      rw [← chosen]
      exact sublist.length_le
    have lower : floor ≤ degree := above source (List.mem_cons_self ..)
    have next (v : Fin n) (member : v ∈ sources) : degree ≤ outDegree A v :=
      monotone ((List.pairwise_cons.mp ordered).1 v member)
    simp only [supports,List.mem_flatMap,List.mem_map]
    refine ⟨degree,List.mem_range'_1.mpr ⟨lower,by omega⟩,actualTargets A source,?_,
      actualSupport A sources, ih (List.pairwise_cons.mp ordered).2 degree next,rfl⟩
    exact List.mem_sublistsLen.mpr ⟨sublist,chosen⟩

theorem edgeLists_complete {n : ℕ} (A : Adjacency n)
    (loopless : ∀ v, ¬(graph A).Adj v v) (monotone : Monotone (outDegree A)) :
    ∃ edges ∈ edgeLists n, ∀ s t : Fin n, (s,t) ∈ edges ↔ (graph A).Adj s t := by
  refine ⟨actualSupport A (List.finRange n),
    actualSupport_listed A _ loopless monotone (List.pairwise_le_finRange n) 0 (fun _ _ => Nat.zero_le _),?_⟩
  intro s t
  simp only [actualSupport,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,connected,rfl,rfl⟩
    exact (mem_actualTargets A _ _ loopless).mp connected
  · intro connected
    exact ⟨s,t,(mem_actualTargets A s t loopless).mpr connected,rfl,rfl⟩

private def foldList {α β : Type*} (done : α → Bool) (step : α → β → α) : List β → α → α
  | [],state => state
  | item::rest,state => if done state then state else foldList done step rest (step state item)

private theorem foldList_done {α β : Type*} (done : α → Bool) (step : α → β → α)
    (items : List β) (state : α) (stopped : done state = true) : foldList done step items state = state := by
  cases items <;> simp [foldList,stopped]

private theorem foldList_append {α β : Type*} (done : α → Bool) (step : α → β → α)
    (first second : List β) (state : α) :
    foldList done step (first++second) state = foldList done step second (foldList done step first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons item rest ih =>
    cases known : done state <;> simp [foldList,known,ih,foldList_done]

private theorem foldList_flatMap {α β γ : Type*} (done : α → Bool) (step : α → γ → α)
    (expand : β → List γ) (items : List β) (state : α) :
    foldList done step (items.flatMap expand) state =
      foldList done (fun seen item => foldList done step (expand item) seen) items state := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih =>
    cases known : done state
    · simp [foldList,known,List.flatMap_cons,foldList_append,ih]
    · simp [foldList,known,foldList_done]

private theorem foldList_map {α β γ : Type*} (done : α → Bool) (step : α → γ → α)
    (applyTo : β → γ) (items : List β) (state : α) :
    foldList done step (items.map applyTo) state =
      foldList done (fun seen item => step seen (applyTo item)) items state := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih => simp [foldList,ih]

private theorem foldList_eq_foldl {α β : Type*} (done : α → Bool) (step : α → β → α)
    (items : List β) (state : α) :
    foldList done step items state = items.foldl (fun seen item => if done seen then seen else step seen item) state := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih =>
    cases known : done state
    · simp [foldList,known,ih]
    · simp [foldList,known,← ih,foldList_done]

private def visit {n : ℕ} {α : Type*} (done : α → Bool) (step : α → List (Edge n) → α) :
    List (Fin n) → ℕ → List (Edge n) → α → α
  | [],_,chosen,state => if done state then state else step state chosen
  | source::rest,floor,chosen,state =>
    let allowed := targets source
    foldList done (fun before degree =>
      foldList done (fun seen row =>
        visit done step rest degree (chosen++row.map (fun target => (source,target))) seen)
        (allowed.sublistsLen degree) before)
      (List.range' floor (allowed.length+1-floor)) state

private theorem visit_eq {n : ℕ} {α : Type*} (done : α → Bool) (step : α → List (Edge n) → α)
    (sources : List (Fin n)) (floor : ℕ) (earlier : List (Edge n)) (state : α) :
    visit done step sources floor earlier state =
      foldList done (fun before support => step before (earlier++support)) (supports sources floor) state := by
  induction sources generalizing floor earlier state with
  | nil => simp [visit,supports,foldList]
  | cons source rest ih =>
    simp only [visit,supports,foldList_flatMap,foldList_map,ih,List.append_assoc]

/-- Visit retained supports in depth-first order and stop before
constructing another graph once the consumer is finished. -/
def foldUntil {n : ℕ} {α : Type*} (done : α → Bool) (step : α → List (Edge n) → α) (state : α) : α :=
  visit done step (List.finRange n) 0 [] state

theorem foldUntil_eq_foldl {n : ℕ} {α : Type*} (done : α → Bool) (step : α → List (Edge n) → α) (state : α) :
    foldUntil done step state = (edgeLists n).foldl (fun before item => if done before then before else step before item) state := by
  simp only [foldUntil,edgeLists,visit_eq,List.nil_append,foldList_eq_foldl]

private def visitSublists {α β : Type*} (done : β → Bool) (step : β → List α → β) :
    List α → List α → β → β
  | [],chosen,state => if done state then state else step state chosen.reverse
  | item::rest,chosen,state =>
    if done state then state
    else visitSublists done step rest (item::chosen) (visitSublists done step rest chosen state)

private theorem visitSublists_eq {α β : Type*} (done : β → Bool) (step : β → List α → β)
    (items chosen : List α) (state : β) :
    visitSublists done step items chosen state =
      foldList done (fun before part => step before (chosen.reverse++part)) items.sublists' state := by
  induction items generalizing chosen state with
  | nil => simp [visitSublists,foldList]
  | cons item rest ih =>
    rw [List.sublists'_cons,foldList_append,foldList_map]
    cases stopped : done state
    · simp [visitSublists,stopped,ih,List.reverse_cons,List.append_assoc]
    · rw [visitSublists,ite_eq_left stopped,foldList_done done _ _ _ stopped,foldList_done done _ _ _ stopped]

/-- Visit each sublist when its membership choices have been made. The
consumer can stop the traversal without generating the remaining sublists. -/
def foldSublistsUntil {α β : Type*} (done : β → Bool) (step : β → List α → β) (items : List α) (state : β) : β :=
  visitSublists done step items [] state

theorem foldSublistsUntil_eq_foldl {α β : Type*} (done : β → Bool) (step : β → List α → β)
    (items : List α) (state : β) :
    foldSublistsUntil done step items state =
      items.sublists'.foldl (fun before part => if done before then before else step before part) state := by
  simp only [foldSublistsUntil,visitSublists_eq,List.reverse_nil,List.nil_append,foldList_eq_foldl]

/-- Sublists of length at most the remaining capacity, in depth-first order. -/
def smallSublists {α : Type*} : List α → ℕ → List (List α)
  | [],_ => [[]]
  | _::_,0 => [[]]
  | item::rest,capacity+1 =>
    smallSublists rest (capacity+1) ++ (smallSublists rest capacity).map (item :: ·)

theorem mem_smallSublists {α : Type*} (items chosen : List α) (capacity : ℕ) :
    chosen ∈ smallSublists items capacity ↔ List.Sublist chosen items ∧ chosen.length ≤ capacity := by
  induction items generalizing chosen capacity with
  | nil => cases chosen <;> simp [smallSublists]
  | cons item rest ih =>
    cases capacity with
    | zero => cases chosen <;> simp [smallSublists]
    | succ capacity =>
      simp only [smallSublists,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
      constructor
      · rintro (⟨included,size⟩ | ⟨part,⟨included,size⟩,rfl⟩)
        · exact ⟨Or.inl included,size⟩
        · exact ⟨Or.inr ⟨part,rfl,included⟩,Nat.succ_le_succ size⟩
      · rintro ⟨included,size⟩
        rcases included with earlier | ⟨part,rfl,earlier⟩
        · exact Or.inl ⟨earlier,size⟩
        · exact Or.inr ⟨part,⟨earlier,Nat.le_of_succ_le_succ size⟩,rfl⟩

private def visitSmallSublists {α β : Type*} (done : β → Bool) (step : β → List α → β) :
    List α → List α → ℕ → β → β
  | [],chosen,_,state => if done state then state else step state chosen.reverse
  | _::_,chosen,0,state => if done state then state else step state chosen.reverse
  | item::rest,chosen,capacity+1,state =>
    if done state then state
    else visitSmallSublists done step rest (item::chosen) capacity
      (visitSmallSublists done step rest chosen (capacity+1) state)

private theorem visitSmallSublists_eq {α β : Type*} (done : β → Bool) (step : β → List α → β)
    (items chosen : List α) (capacity : ℕ) (state : β) :
    visitSmallSublists done step items chosen capacity state =
      foldList done (fun before part => step before (chosen.reverse++part))
        (smallSublists items capacity) state := by
  induction items generalizing chosen capacity state with
  | nil => simp [visitSmallSublists,smallSublists,foldList]
  | cons item rest ih =>
    cases capacity with
    | zero => simp [visitSmallSublists,smallSublists,foldList]
    | succ capacity =>
      rw [smallSublists,foldList_append,foldList_map]
      cases stopped : done state
      · simp [visitSmallSublists,stopped,ih,List.reverse_cons,List.append_assoc]
      · rw [visitSmallSublists,ite_eq_left stopped,foldList_done done _ _ _ stopped,
          foldList_done done _ _ _ stopped]

/-- Apply the step as soon as a sublist is fixed. Stop once the consumer is
done, and omit branches that exceed the capacity. -/
def foldSmallSublistsUntil {α β : Type*} (done : β → Bool) (step : β → List α → β)
    (items : List α) (capacity : ℕ) (state : β) : β :=
  visitSmallSublists done step items [] capacity state

theorem foldSmallSublistsUntil_eq_foldl {α β : Type*} (done : β → Bool) (step : β → List α → β)
    (items : List α) (capacity : ℕ) (state : β) :
    foldSmallSublistsUntil done step items capacity state =
      (smallSublists items capacity).foldl (fun before part => if done before then before else step before part)
        state := by
  simp only [foldSmallSublistsUntil,visitSmallSublists_eq,List.reverse_nil,List.nil_append,foldList_eq_foldl]

end DirectedFlowCutGap.EdgeFactorOrderedGeneration
