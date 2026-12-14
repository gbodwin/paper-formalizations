import OnlineReachabilityPreservers.BayContact

/-! Transfer the long-row walk to the restriction containing the
incoming return. No simultaneous choice of returns is needed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem Trace.landing (h : Trace rows cut W) (ss : ∀ i, (rows i).Nodup)
    {i x} (long : W < (rows i).length) (e : Landing cut W x i) : Landing rows W x i := by
  obtain ⟨u,B,C,D,xu,lt,m,b,c,d,v,w,f,g,k⟩ := e
  rw [h.keep i long] at lt
  exact ⟨u,B,C,D,h.up ss xu,lt,(h.sub i).subset m,b,c,d,v,w,h.up ss f,h.up ss g,h.up ss k⟩

theorem opposite (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows W)
    (safe : WideSafe rows W) (free : BridgeFree (Before rows) 8)
    {i s t} (long : W < (rows i).length) (st : Before rows i s t)
    (block : (rows i).idxOf s/W = (rows i).idxOf t/W) (arr : Landing rows W s i)
    (w : OtherRowWalk rows i s t 7) (repeatAt : w.row 2 = w.row 6)
    (large : ∀ j < 7, W < (rows (w.row j)).length) : False := by
  obtain ⟨z,B,C,D,sz,hi,ret⟩ := arr
  have tz : Before rows i t z := ⟨st.2.1,sz.2.1,lt_of_not_ge fun le =>
    (block.symm.trans_lt hi).not_ge (Nat.div_le_div_right le)⟩
  obtain ⟨cut,h,back⟩ := trace_return ss meet safe free long sz ret
  let v : OtherRowWalk cut i s t 7 := ⟨w.vertex,w.row,w.first,w.last,fun j hj =>
    ⟨(w.step j hj).1,h.down (large j hj) (w.step j hj).2⟩⟩
  have seven : BridgeFree (Before cut) 7 := fun _ k => h.free ss free (by omega)
  have low {l} (q : OtherRowWalk cut i s t l) : 7 ≤ l := by
    by_contra! bad
    exact (h.safe.noWalkSeven h.meet seven (by omega) (h.down long st)).false q
  exact Fjord.incoming h.meet h.safe seven v (fun q => low q) repeatAt (h.down long st)
    back (h.down long tz)

theorem Trace.move (h : Trace rows cut W) (ss : ∀ i, (rows i).Nodup)
    (large : ∀ i, ∀ x ∈ T i, W < (rows i).length)
    {d} (b : Bridge (Before (marked rows W T)) d) :
    ∃ c : Bridge (Before (marked cut W T)) d, c.vertex = b.vertex ∧ c.river.fst = b.river.fst := by
  have step {j x y} (e : Before (marked rows W T) j x y) :
      Before (marked cut W T) (slot cut j) x y :=
    h.preserve ss e (h.down (large _ _ (mem_marked.mp e.1).2.2) (project ss e))
  exact ⟨⟨b.vertex,fun a => slot cut (b.arc a),slot cut b.river,b.distinctVertices,
    fun a c e => b.distinctArcs (h.slot_inj (b.arcStep a).1 (b.arcStep c).1 e),
    fun a e => b.river_ne_arc a (h.slot_inj b.riverStep.1 (b.arcStep a).1 e),
    step b.riverStep,fun a => step (b.arcStep a)⟩,rfl,rfl⟩

end OnlineReachabilityPreservers.Bay
