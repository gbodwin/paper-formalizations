import OnlineReachabilityPreservers.SteinerUnaryThinOriginalPhase
import OnlineReachabilityPreservers.SteinerUnaryThinServiceReplies

/-! The native service flags and accumulated rounded arcs recover the exact Section 5 thin graph. -/

namespace OnlineReachabilityPreservers

open Finset

private theorem thinReplies_append {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (supply : ℕ) (first rest : List (Fin n × Fin n))
    (cells : List (List Bool)) :
    let prior := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply first cells
    steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply (first++rest) cells =
      steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply first cells ++
        steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply rest prior.2 := by
  induction first generalizing cells with
  | nil => rfl
  | cons demand first ih =>
    simp only [List.cons_append,steinerThinServiceRepliesFrom,steinerThinNativeTraceFrom,ih]

private theorem thinReplies_length {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (supply : ℕ) (demands : List (Fin n × Fin n))
    (cells : List (List Bool)) :
    (steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply demands cells).length=demands.length := by
  simpa only [List.length_map] using congrArg List.length
    (steinerThinServiceRepliesFrom_requests arcs keys ceiling factor samples supply demands cells)

private theorem thinReplies_at {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (supply : ℕ) (demands : List (Fin n × Fin n))
    (cells : List (List Bool)) (i : Fin demands.length) :
    let d := demands.get i
    let prior := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply (demands.take i.val) cells
    let up := steinerThinLoadStep arcs keys prior.2 ceiling d supply
    let reply : SteinerThinServiceReply n :=
      ⟨d,steinerThinRoundedServiceFlag samples factor up.1 d.1 d.2,
        steinerThinRoundedSampleArcs samples factor up.1,up.2⟩
    (steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply demands cells)[i.val]?=some reply ∧
      (steinerThinNativeTraceFrom arcs keys ceiling factor samples supply (demands.take (i.val+1)) cells).2=up.1 := by
  intro d prior up reply
  let first := demands.take i.val
  let rest := demands.drop (i.val+1)
  have tail : demands.drop i.val=d::rest := List.drop_eq_getElem_cons i.isLt
  have split : first++(d::rest)=demands := by
    rw [← tail]
    exact List.take_append_drop _ _
  have oneMore : demands.take (i.val+1)=first++[d] := List.take_succ_eq_append_getElem i.isLt
  let early := steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply first cells
  have before : early.length=i.val := by
    change (steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply first cells).length=i.val
    rw [thinReplies_length,List.length_take,Nat.min_eq_left i.isLt.le]
  have replies : steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply demands cells =
      early++reply::steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply rest up.1 := by
    have append := thinReplies_append arcs keys ceiling factor samples supply first (d::rest) cells
    rw [split] at append
    exact append
  constructor
  · rw [replies,List.getElem?_append_right (Nat.le_of_eq before),before,Nat.sub_self]
    rfl
  · rw [oneMore,steinerThinNativeTraceFrom_append]
    rfl

private abbrev ThinReplyRoundArcs (n : ℕ) := List (Fin n × Fin n)

private def thinReplyRoundSample {n : ℕ} (G : Arcs (Fin n))
    (sample : ThinSample G) (rejections : G → ℕ) :
    Fin G.card → Fin G.card × ℕ :=
  fun i => (sample ((steinerArcIndex G).symm i),rejections ((steinerArcIndex G).symm i))

/-- The canonical replies use the exact supplied sample and initial zero table. -/
noncomputable def steinerUnaryCanonicalThinReplies {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G)
    (rejections : G → ℕ) (demands : ThinReplyRoundArcs n) : List (SteinerThinServiceReply n) :=
  steinerThinServiceRepliesFrom (steinerPresentArcQueries G) (steinerAllArcQueries n) G.card.bits
    (thinRoundingFactor n (steinerThinThreshold n)).bits (steinerUnaryThinCacheCanonicalSamples G (thinReplyRoundSample G sample rejections))
    G.card demands (steinerUnaryCanonicalThinCells n G.card)

private theorem thinReplyRoundLength {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G)
    (rejections : G → ℕ) (demands : ThinReplyRoundArcs n) :
    (steinerUnaryCanonicalThinReplies G sample rejections demands).length=demands.length :=
  thinReplies_length _ _ _ _ _ _ _ _

/-- The reply at each reveal has exactly the rounded graph and miss bit of that revealed prefix. -/
theorem steinerUnaryCanonicalThinReplies_at {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G)
    (rejections : G → ℕ) (demands : ThinReplyRoundArcs n)
    (feasible : ∀ d ∈ demands, Reach G d.1 d.2) (i : Fin demands.length) :
    let d := demands.get i
    let rounded := roundedThinArcs G (thinRoundingFactor n (steinerThinThreshold n))
      (thinCoverRun G (demands.take (i.val+1))) sample
    ∃ reply : SteinerThinServiceReply n,
      (steinerUnaryCanonicalThinReplies G sample rejections demands)[i.val]?=some reply ∧
      reply.request=d ∧ reply.rounded.toFinset=rounded ∧
      reply.miss=decide (d.1 ∉ reaches rounded d.2) := by
  intro d rounded
  let arcs := steinerPresentArcQueries G
  let keys := steinerAllArcQueries n
  let cells := steinerUnaryCanonicalThinCells n G.card
  let factor := (thinRoundingFactor n (steinerThinThreshold n)).bits
  let records := thinReplyRoundSample G sample rejections
  let samples := steinerUnaryThinCacheCanonicalSamples G records
  let prior := steinerThinNativeTraceFrom arcs keys G.card.bits factor samples G.card (demands.take i.val) cells
  let up := steinerThinLoadStep arcs keys prior.2 G.card.bits d G.card
  let reply : SteinerThinServiceReply n :=
    ⟨d,steinerThinRoundedServiceFlag samples factor up.1 d.1 d.2,steinerThinRoundedSampleArcs samples factor up.1,up.2⟩
  have agrees := thinReplies_at arcs keys G.card.bits factor samples G.card demands cells i
  change (steinerUnaryCanonicalThinReplies G sample rejections demands)[i.val]?=some reply ∧
    (steinerUnaryThinOriginalPhaseTrace G records (demands.take (i.val+1))).2=up.1 at agrees
  obtain ⟨table,encoded,loads,_⟩ := steinerUnaryCanonicalThinTrace_loads G records (demands.take (i.val+1))
    (fun req seen => feasible req (List.mem_of_mem_take seen))
  change EncodesThinLoadTable table (steinerUnaryThinOriginalPhaseTrace G records (demands.take (i.val+1))).2 (G.card+1) at encoded
  rw [agrees.2] at encoded
  have edges := steinerUnaryCanonicalThinRounded_edges G sample rejections table up.1 encoded
  have miss := steinerUnaryCanonicalThinRounded_miss G sample rejections table up.1 encoded d.1 d.2
  rw [loads] at edges miss
  exact ⟨reply,agrees.1,rfl,edges,miss⟩

/-- A recorded miss is exactly the failure event that triggers the checked whole-graph fallback. -/
theorem steinerUnaryCanonicalThinReplies_failure {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G)
    (rejections : G → ℕ) (demands : ThinReplyRoundArcs n)
    (feasible : ∀ d ∈ demands, Reach G d.1 d.2) :
    (∃ reply ∈ steinerUnaryCanonicalThinReplies G sample rejections demands, reply.miss=true) ↔
      ThinRoundFailure G (thinRoundingFactor n (steinerThinThreshold n)) sample demands := by
  let replies := steinerUnaryCanonicalThinReplies G sample rejections demands
  have count : replies.length=demands.length := thinReplyRoundLength G sample rejections demands
  constructor
  · rintro ⟨reply,seen,missed⟩
    obtain ⟨j,fromList⟩ := List.mem_iff_get.mp seen
    let i : Fin demands.length := ⟨j.val,count ▸ j.isLt⟩
    obtain ⟨wanted,slot,_,_,flag⟩ := steinerUnaryCanonicalThinReplies_at G sample rejections demands feasible i
    have before : replies[i.val]?=some reply := by
      change replies[j.val]?=some reply
      exact (List.getElem?_eq_getElem j.isLt).trans (congrArg some fromList)
    have same : reply=wanted := Option.some.inj (before.symm.trans slot)
    exact ⟨i,of_decide_eq_true (flag.symm.trans (same ▸ missed))⟩
  · rintro ⟨i,missed⟩
    obtain ⟨reply,slot,_,_,flag⟩ := steinerUnaryCanonicalThinReplies_at G sample rejections demands feasible i
    exact ⟨reply,List.mem_of_getElem? slot,flag.trans (decide_eq_true missed)⟩

/-- The native collector can use every rounded record or just their last set, since rounding is monotone. -/
theorem steinerUnaryCanonicalThinReplies_purchases {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G)
    (rejections : G → ℕ) (demands : ThinReplyRoundArcs n)
    (feasible : ∀ d ∈ demands, Reach G d.1 d.2) :
    let replies := steinerUnaryCanonicalThinReplies G sample rejections demands
    let factor := thinRoundingFactor n (steinerThinThreshold n)
    ((replies.flatMap SteinerThinServiceReply.rounded).toFinset : Arcs (Fin n)) =
      if demands.isEmpty then ∅ else roundedThinArcs G factor (thinCoverRun G demands) sample := by
  intro replies factor
  by_cases empty : demands=[]
  · subst demands
    rfl
  · have nonempty := List.isEmpty_eq_false_iff.mpr empty
    simp only [nonempty,Bool.false_eq_true,ite_false]
    have count : replies.length=demands.length := thinReplyRoundLength G sample rejections demands
    have positive : 0<demands.length := List.length_pos_iff.mpr empty
    have final : demands.length-1+1=demands.length := by omega
    ext edge
    simp only [List.mem_toFinset,List.mem_flatMap]
    constructor
    · rintro ⟨reply,seen,paid⟩
      obtain ⟨j,fromList⟩ := List.mem_iff_get.mp seen
      let i : Fin demands.length := ⟨j.val,count ▸ j.isLt⟩
      obtain ⟨wanted,slot,_,edges,_⟩ := steinerUnaryCanonicalThinReplies_at G sample rejections demands feasible i
      have before : replies[i.val]?=some reply := by
        change replies[j.val]?=some reply
        exact (List.getElem?_eq_getElem j.isLt).trans (congrArg some fromList)
      have same : reply=wanted := Option.some.inj (before.symm.trans slot)
      have member : edge∈wanted.rounded.toFinset := List.mem_toFinset.mpr (same ▸ paid)
      rw [edges] at member
      have loads := thinCoverRun_prefix G (List.take_prefix (i.val+1) demands) feasible
      exact roundedThinArcs_mono G factor sample loads member
    · intro paid
      let i : Fin demands.length := ⟨demands.length-1,by omega⟩
      obtain ⟨reply,slot,_,edges,_⟩ := steinerUnaryCanonicalThinReplies_at G sample rejections demands feasible i
      have prefixes : demands.take (i.val+1)=demands := by
        change demands.take (demands.length-1+1)=demands
        rw [final,List.take_length]
      rw [prefixes] at edges
      exact ⟨reply,List.mem_of_getElem? slot,List.mem_toFinset.mp (edges ▸ paid)⟩

/-- The graph selected by the native miss stream and rounded rows equals the checked thin controller. -/
theorem steinerUnaryCanonicalThinReplies_thinRoundRun {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G)
    (rejections : G → ℕ) (demands : ThinReplyRoundArcs n)
    (feasible : ∀ d ∈ demands, Reach G d.1 d.2) :
    let replies := steinerUnaryCanonicalThinReplies G sample rejections demands
    (if ∃ reply ∈ replies, reply.miss=true then G else (replies.flatMap SteinerThinServiceReply.rounded).toFinset) =
      thinRoundRun G (thinRoundingFactor n (steinerThinThreshold n)) sample demands := by
  classical
  intro replies
  by_cases empty : demands=[]
  · subst demands
    simp [replies,steinerUnaryCanonicalThinReplies,steinerThinServiceRepliesFrom,thinRoundRun]
  · have nonempty := List.isEmpty_eq_false_iff.mpr empty
    have missed := steinerUnaryCanonicalThinReplies_failure G sample rejections demands feasible
    have bought := steinerUnaryCanonicalThinReplies_purchases G sample rejections demands feasible
    unfold thinRoundRun
    simp only [nonempty,Bool.false_eq_true,ite_false]
    by_cases failure : ThinRoundFailure G (thinRoundingFactor n (steinerThinThreshold n)) sample demands
    · rw [ite_eq_left failure,ite_eq_left (missed.mpr failure)]
    · have check := fun h => failure (missed.mp h)
      rw [ite_eq_right failure,ite_eq_right check]
      simpa only [nonempty,Bool.false_eq_true,ite_false] using bought

end OnlineReachabilityPreservers
