import OnlineReachabilityPreservers.SteinerBitOrders
import OnlineReachabilityPreservers.SteinerThinReplay

/-! The arbitrary-threshold thin algorithm with exact word work on supplied arc rows and an indexed sample. -/

namespace OnlineReachabilityPreservers

private abbrev ThinStandaloneRows (n : ℕ) := List (Fin n × Fin n)
private abbrev ThinStandaloneGraph (n : ℕ) := {rows : ThinStandaloneRows n // rows.Nodup}

/-- Prepare the indexed sample once per prefix and charge the recorded thin service work. -/
def thinRoundFromIndexedSampleWithWordWork {n : ℕ} (graph : ThinStandaloneGraph n) (τ : ℕ)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (sample : ThinSample graph.val.toFinset) (requests : ThinStandaloneRows n) : Arcs (Fin n) × ℕ :=
  let G := graph.val.toFinset
  let prepared := prepareThinThresholdListByIndexWithWordWork G G.card rfl index (sample ∘ index.symm)
  let served := thinRoundRunFromThresholdListWithServiceWork G graph G.card prepared.1 (thinRoundingFactor n τ) requests
  (served.1.1,prepared.2+served.2)

/-- The evaluator returns the exact thin preserver and has polynomial recorded work for any supplied threshold. -/
theorem thinRoundFromIndexedSampleWithWordWork_spec {n : ℕ} (graph : ThinStandaloneGraph n) (τ : ℕ)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (sample : ThinSample graph.val.toFinset) (requests : ThinStandaloneRows n)
    (feasible : ∀ d∈requests, Reach graph.val.toFinset d.1 d.2) :
    let G := graph.val.toFinset
    let out := thinRoundFromIndexedSampleWithWordWork graph τ index sample requests
    out.1=thinRoundRun G (thinRoundingFactor n τ) sample requests ∧
      out.2≤11*G.card+4+steinerThinServiceWorkPolynomial n G.card requests.length := by
  intro G out
  let m := G.card
  let factor := thinRoundingFactor n τ
  let indexed := sample ∘ index.symm
  let prepared := prepareThinThresholdListByIndexWithWordWork G m rfl index indexed
  let served := thinRoundRunFromThresholdListWithServiceWork G graph m prepared.1 factor requests
  obtain ⟨rows,count,within,charge⟩ := prepareThinThresholdListByIndexWithWordWork_spec G m rfl index indexed
  have sameSample : (fun edge => indexed (index edge))=sample := by
    funext e
    simp only [indexed,Function.comp_apply,Equiv.symm_apply_apply]
  have converted := prepareThinThresholdRowsByIndex_eq G m rfl index indexed
  rw [sameSample] at converted
  have sameRows : prepared.1.val.toFinset=(prepareThinThresholdRowsWithSeedReads G m sample).1 := by
    rw [rows,converted]
  constructor
  · have sameWork := (thinRoundRunFromThresholdListWithServiceWork_spec G graph m prepared.1 factor requests).1
    change served.1.1=_
    calc
      _ = (thinRoundRunFromThresholdListWithIntervalWork G graph m prepared.1 factor requests).1.1 :=
        congrArg Prod.fst sameWork
      _ = (thinRoundRunFromThresholdRows G m factor prepared.1.val.toFinset requests).1 :=
        congrArg Prod.fst (thinRoundRunFromThresholdListWithIntervalWork_eq G graph rfl m rfl prepared.1 factor requests)
      _ = (thinRoundRunWithSearchWork G factor sample requests).1 := by
        rw [sameRows,thinRoundRunFromThresholdRows_eq G m rfl factor sample]
      _ = _ := (thinRoundRunWithSearchWork_spec G factor sample requests feasible).1
  · change prepared.2+served.2≤11*m+4+_
    have clock := thinRoundRunFromThresholdListWithServiceWork_bound G graph rfl m rfl prepared.1 within count.le
      factor requests feasible
    rw [charge]
    exact Nat.add_le_add_left (clock.trans (steinerThinServiceWorkBound_le n m requests.length)) _

/-- Theorem 19's arbitrary-threshold rate holds for the same online evaluator with bounded recorded word work. -/
theorem theorem19_thin_preserver_word_work {n : ℕ} (graph : ThinStandaloneGraph n)
    (index : graph.val.toFinset ≃ Fin graph.val.toFinset.card)
    (Z : Arcs (Fin n)) (sub : Z⊆graph.val.toFinset) (τ : ℕ)
    (requests : ThinStandaloneRows n) (distinct : requests.Nodup)
    (thin : ∀ d∈requests,(reachInterval graph.val.toFinset d).card≤τ)
    (nonself : ∀ d∈requests,d.1≠d.2) (feasible : ∀ d∈requests,Reach Z d.1 d.2) :
    let G := graph.val.toFinset
    let run (sample : ThinSample G) (D : ThinStandaloneRows n) :=
      thinRoundFromIndexedSampleWithWordWork graph τ index sample D
    (∀ (sample : ThinSample G) (D : ThinStandaloneRows n), D <+: requests →
      (run sample D).1⊆G ∧ Preserves G (run sample D).1 D ∧
        (run sample D).2≤11*G.card+4+steinerThinServiceWorkPolynomial n G.card D.length) ∧
    (∀ (sample : ThinSample G) (D E : ThinStandaloneRows n), D <+: E → E <+: requests →
      (run sample D).1⊆(run sample E).1) ∧
    thinMean G (fun sample => (run sample requests).1)≤
      ((thinRoundingFactor n τ : ℝ)*((G.card.log2 : ℝ)+2)+1)*Z.card := by
  intro G run
  have reachable (D : ThinStandaloneRows n) (part : D <+: requests) :
      ∀ d∈D,Reach G d.1 d.2 :=
    fun d present => reach_mono sub (feasible d (part.subset present))
  constructor
  · intro sample D part
    obtain ⟨graphEq,clock⟩ := thinRoundFromIndexedSampleWithWordWork_spec graph τ index sample D (reachable D part)
    change (run sample D).1 = _ at graphEq
    rw [graphEq]
    obtain ⟨within,correct⟩ := thinRoundRun_correct G (thinRoundingFactor n τ) sample D (reachable D part)
    exact ⟨within,correct,clock⟩
  constructor
  · intro sample D E grows part
    have old := (thinRoundFromIndexedSampleWithWordWork_spec graph τ index sample D (reachable D (grows.trans part))).1
    have new := (thinRoundFromIndexedSampleWithWordWork_spec graph τ index sample E (reachable E part)).1
    change (run sample D).1 = _ at old
    change (run sample E).1 = _ at new
    rw [old,new]
    exact thinRoundRun_prefix G (thinRoundingFactor n τ) sample grows (reachable E part)
  · have result (sample : ThinSample G) : (run sample requests).1=thinRoundRun G (thinRoundingFactor n τ) sample requests :=
      (thinRoundFromIndexedSampleWithWordWork_spec graph τ index sample requests (reachable requests List.prefix_rfl)).1
    simp only [result]
    simpa only [Fintype.card_fin] using thinRoundRun_competitive G Z sub τ requests distinct thin nonself feasible

end OnlineReachabilityPreservers
