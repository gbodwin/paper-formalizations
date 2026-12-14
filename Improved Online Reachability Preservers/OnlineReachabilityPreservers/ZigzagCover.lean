import OnlineReachabilityPreservers.ZigzagPrune
import OnlineReachabilityPreservers.ReturnTrace

/-! Use any side of each short cycle to pay for its removal. Only
selected returns and their possible descending continuations are charged. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L T : ℕ} {rows kept : Fin p → List (Fin n)}
  {E : Finset (Fin p × Fin n)} {B : Finset (Fin p × Fin n × Fin n)}

/-- A triple (i,x,y) marks the return from y to x off i.
Each qualifying occurrence has at least T different x. -/
noncomputable def heavy (B : Finset (Fin p × Fin n × Fin n)) (T : ℕ) :=
  (univ : Finset (Fin p × Fin n)).filter fun t =>
    T ≤ (univ.filter fun x => (t.1,x,t.2) ∈ B).card

/-- The label paired with x must be accessible by two strict decreases
starting on the marked row. This set only uses the original family. -/
noncomputable def terminals (rows : Fin p → List (Fin n))
    (B : Finset (Fin p × Fin n × Fin n)) :=
  (univ : Finset (Fin n × Fin p)).filter fun e =>
    ∃ i j y z, (i,e.1,y) ∈ B ∧ j < i ∧ e.2 < j ∧ Before rows j y z ∧ z ∈ rows e.2

/-- An exceptional incidence or a well-supplied occurrence on any side
of every short cycle. A chosen alternative return need not lie on the cycle. -/
structure Cover (rows : Fin p → List (Fin n)) (h T : ℕ)
    (B : Finset (Fin p × Fin n × Fin n)) (E : Finset (Fin p × Fin n)) : Prop where
  valid : B ⊆ pairs rows rows h
  hit : ∀ x l A, Interior.Trace rows x x l A → l.Nodup → l ≠ [] → l.length ≤ h+1 →
    (A ∩ (E ∪ heavy B T)).Nonempty

theorem paid (ok : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (rich : ∀ i y, y ∈ kept i → Supply rows h D L i y)
    (valid : B ⊆ pairs rows rows h) (T : ℕ) :
    (pieceIncidences kept univ ∩ heavy B T).card * (T*D*L*D) ≤
      (4*h)^2 * (terminals rows B).card := by
  let S := pieceIncidences kept univ ∩ heavy B T
  let P := B ∩ pairs rows kept h
  let fiber (t : Fin p × Fin n) := P.filter fun r => (r.1,r.2.2) = t
  have many (t) (m : t ∈ S) : T ≤ (fiber t).card := by
    obtain ⟨on,hi⟩ := mem_inter.mp m
    have present := (mem_pieceIncidences.mp on).2
    apply (mem_filter.mp hi).2.trans
    apply card_le_card_of_injOn (fun x => (t.1,x,t.2))
    · intro x hx
      have mark := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mark,mem_filter.mpr
        ⟨mem_univ _,present,(mem_filter.mp (valid mark)).2.2⟩⟩,rfl⟩
    intro x _ y _ e
    exact (Prod.mk.inj (Prod.mk.inj e).2).1
  have share : S.card*T ≤ P.card := by
    rw [← smul_eq_mul,← sum_const]
    apply (sum_le_sum many).trans
    have dis : (S : Set (Fin p × Fin n)).PairwiseDisjoint fiber := by
      intro q _ r _ ne
      exact disjoint_left.mpr fun _ a b =>
        ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
    rw [← card_biUnion dis]
    exact card_le_card fun _ m => by
      obtain ⟨_,_,inside⟩ := mem_biUnion.mp m
      exact (mem_filter.mp inside).1
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ share))).trans ?_
  refine subset_bound ok large rich P _ inter_subset_right ?_
  intro t m j a z lt early step on
  exact mem_filter.mpr ⟨mem_univ _,_,_,_,_,(mem_inter.mp m).1,lt,early,step,on⟩

theorem Cover.safe (cov : Cover rows h T B E)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) :
    NoCycle (erasePieceIncidences kept (E ∪ heavy B T)) h := by
  let out := erasePieceIncidences kept (E ∪ heavy B T)
  have inside (i) := (erasePieceIncidences_sublist kept (E ∪ heavy B T) i).trans (sub i)
  intro i x y l step path nd off size
  have cycle : Route out x x (i::l) := .cons step path
  obtain ⟨A,tr,_,away⟩ := Interior.trace_of_route ss inside
    (E := E ∪ heavy B T) (fun _ _ m => (mem_erasePieceIncidences.mp m).2) cycle
  obtain ⟨q,m⟩ := cov.hit _ _ _ tr (List.nodup_cons.mpr ⟨off,nd⟩) (by simp) (by simpa)
  exact disjoint_left.mp away (mem_inter.mp m).1 (mem_inter.mp m).2

end OnlineReachabilityPreservers.DescendingReturn
