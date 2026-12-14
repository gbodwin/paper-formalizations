import OnlineReachabilityPreservers.BayOpposite

/-! A bridge among departures needs a selected landing at its terminal
and a selected nonlanding at its source. Either uniform choice is safe. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem split (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows W)
    (safe : WideSafe rows W) (free : BridgeFree (Before rows) 8)
    (sub : ∀ i, T i ⊆ (rows i).toFinset) (cross : ∀ i, ∀ x ∈ T i, Crossing rows W i x)
    (side : (∀ i, ∀ x ∈ T i, Landing rows W x i) ∨ (∀ i, ∀ x ∈ T i, ¬ Landing rows W x i)) :
    BridgeFree (Before (marked rows W T)) 8 := by
  have large (i) (x) (m : x ∈ T i) : W < (rows i).length := by
    have a := Quay.first (cross i x m)
    by_contra! small
    rw [Nat.div_eq_of_lt ((List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp
      (sub i m))).trans_le small)] at a
    omega
  intro d small
  refine ⟨fun b => ?_⟩
  obtain ⟨_,hs,source⟩ := mem_marked.mp b.riverStep.1
  obtain ⟨mt,ht,target⟩ := mem_marked.mp b.riverStep.2.1
  have long := large _ _ target
  obtain ⟨y,B,C,D,ret,lo⟩ := cross _ _ target
  have yt : Before rows b.river.fst y (b.vertex (Fin.last (d+1))) :=
    ⟨ret.1,mt,lt_of_not_ge fun le => lo.not_ge (Nat.div_le_div_right le)⟩
  obtain ⟨cut,h,e⟩ := trace_return ss meet safe free long yt ret
  obtain ⟨c,v,r⟩ := h.move ss large b
  have out : Crossing cut W c.river.fst (c.vertex (Fin.last (d+1))) := by
    rw [v,r]
    exact ⟨y,B,C,D,e,by rw [h.keep _ long];exact lo⟩
  have obstruction := contact (fun i => (h.sub i).nodup (ss i)) h.meet h.safe (h.free ss free) small c out
  rw [v,r] at obstruction
  obtain ⟨⟨P,m,land⟩,w,eq,use⟩ := obstruction
  rcases side with on|off
  · let q : OtherRowWalk rows b.river.fst (b.vertex 0) (b.vertex (Fin.last (d+1))) 7 :=
      ⟨w.vertex,w.row,w.first,w.last,fun j hj => ⟨(w.step j hj).1,h.up ss (w.step j hj).2⟩⟩
    apply opposite ss meet safe free long (project ss b.riverStep) (hs.trans ht.symm)
      (on _ _ source) q eq
    intro j hj
    obtain ⟨x,hx⟩ := use j hj
    exact large _ x hx
  exact off _ _ m (h.landing ss (large _ _ m) land)

end OnlineReachabilityPreservers.Bay
