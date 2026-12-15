import OnlineReachabilityPreservers.ShoalTurn

/-! An inversion in the later block must span two marked positions
of a single earlier block. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset River MixedBlock Delta
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}
  {P : Fin p} {a b v t : Fin n}

/-- Take the least position reached by any three-comparison return.
Use the path length if the set is empty. -/
noncomputable def earliest (rows : Fin p → List (Fin n)) (P : Fin p) (a : Fin n) : ℕ := by
  classical
  let S := univ.filter fun z => ∃ B C D, EightReturn rows P a z B C D
  exact if h : S.Nonempty then (S.image (rows P).idxOf).min' (h.image _) else (rows P).length

theorem before_iff (on : t ∈ rows P) :
    earliest rows P a < (rows P).idxOf t ↔ Left rows P a t := by
  classical
  let S := univ.filter fun z => ∃ B C D, EightReturn rows P a z B C D
  unfold earliest
  dsimp only
  split
  · rename_i h
    change S.Nonempty at h
    constructor
    · intro lt
      obtain ⟨z,hz,eq⟩ := mem_image.mp (min'_mem (S.image (rows P).idxOf) (h.image _))
      obtain ⟨B,C,D,back⟩ := (mem_filter.mp hz).2
      exact ⟨z,B,C,D,back,back.1,on,eq.trans_lt lt⟩
    · rintro ⟨z,B,C,D,back,zt⟩
      apply lt_of_le_of_lt (min'_le _ ((rows P).idxOf z)
        (mem_image_of_mem (fun z => (rows P).idxOf z) (show z ∈ S from mem_filter.mpr ⟨mem_univ _,B,C,D,back⟩)))
      exact zt.2.2
  · rename_i h
    constructor
    · intro lt
      exact ((List.idxOf_lt_length_iff.mpr on).asymm lt).elim
    · rintro ⟨z,B,C,D,back,_⟩
      exact (h ⟨z,mem_filter.mpr ⟨mem_univ _,B,C,D,back⟩⟩).elim

theorem inversion (turn : Turn rows W T P a b v t)
    (missing : ¬Left rows P a t) :
    earliest rows P b ≤ (rows P).idxOf v ∧
    (rows P).idxOf v < (rows P).idxOf t ∧
    (rows P).idxOf t ≤ earliest rows P a := by
  refine ⟨?_,turn.low.2.2,le_of_not_gt fun lt => missing ((before_iff turn.low.2.1).mp lt)⟩
  obtain ⟨B,C,D,back⟩ := turn.returnPath
  classical
  unfold earliest
  dsimp only
  split
  · exact min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,B,C,D,back⟩))
  · rename_i h
    exact (h ⟨v,mem_filter.mpr ⟨mem_univ _,B,C,D,back⟩⟩).elim

theorem ordered (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (cross : ∀ i, ∀ x ∈ T i, Crossing rows W i x)
    (inc : ∀ P, ∀ a ∈ T P, ∀ b ∈ T P, Before rows P a b →
      (rows P).idxOf a / W = (rows P).idxOf b / W →
      earliest rows P a ≤ earliest rows P b) :
    BridgeFree (Before (marked rows W T)) 8 := by
  apply split ss meet safe free cross
  intro R s t P a b v _ _ _ _ _ _ _ turn
  by_contra h
  obtain ⟨l,m,r⟩ := inversion turn h
  exact (l.trans_lt (m.trans_le r)).not_ge
    (inc P a turn.marked.1 b turn.marked.2.1 turn.high turn.highEq)

end OnlineReachabilityPreservers.Shoal
