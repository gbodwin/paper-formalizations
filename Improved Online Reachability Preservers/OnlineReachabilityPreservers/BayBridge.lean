import OnlineReachabilityPreservers.BaySlot

/-! The steps of one putative bridge have a common strict order,
including the direct comparison. Repeated parents must be long. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem trace_bridge (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows W)
    (safe : WideSafe rows W) (free : BridgeFree (Before rows) 8)
    {d} (b : Bridge (Before (marked rows W T)) d) :
    ∃ cut, Trace rows cut W ∧ Nonempty (Bridge (Before (marked cut W T)) d) := by
  let U (j : ListBlockIndex rows W) (x y : Fin n) :=
    (j = b.river ∧ x = b.vertex 0 ∧ y = b.vertex (Fin.last (d+1))) ∨
    ∃ k, j = b.arc k ∧ x = b.vertex k.castSucc ∧ y = b.vertex k.succ
  have valid : ∀ ⦃j x y⦄, U j x y → Before (marked rows W T) j x y := by
    rintro _ _ _ (⟨rfl,rfl,rfl⟩|⟨k,rfl,rfl,rfl⟩)
    · exact b.riverStep
    · exact b.arcStep k
  have one : ∀ ⦃j x y u v⦄, U j x y → U j u v → x = u ∧ y = v := by
    rintro j x y u v (⟨rfl,rfl,rfl⟩|⟨k,rfl,rfl,rfl⟩) (⟨e,rfl,rfl⟩|⟨l,e,rfl,rfl⟩)
    · exact ⟨rfl,rfl⟩
    · exact (b.river_ne_arc l e).elim
    · exact (b.river_ne_arc k e.symm).elim
    · rw [b.distinctArcs e]
      exact ⟨rfl,rfl⟩
  let F (i : Fin p) (x y : Fin n) := ∃ j : ListBlockIndex rows W, j.fst = i ∧ U j x y
  have steps : ∀ ⦃i x y⦄, F i x y → Before rows i x y := by
    rintro i x y ⟨j,rfl,h⟩
    exact project ss (valid h)
  have single : ∀ ⦃i x y u v⦄, (rows i).length ≤ W → F i x y → F i u v → x = u ∧ y = v := by
    rintro i x y u v small ⟨j,rfl,h⟩ ⟨k,e,f⟩
    have eq := slot_ext e ((slot_zero (valid f).1 (e.symm ▸ small)).trans
      (slot_zero (valid h).1 small).symm)
    subst k
    exact one h f
  let rank (x : Fin n) := (Function.invFun b.vertex x).val
  have inc : ∀ ⦃i x y⦄, F i x y → rank x < rank y := by
    rintro i x y ⟨j,_,⟨_,rfl,rfl⟩|⟨k,_,rfl,rfl⟩⟩ <;>
      simp only [rank,Function.leftInverse_invFun b.distinctVertices _] <;> simp
  obtain ⟨cut,h,keep⟩ := trace_of_steps ss meet free safe F steps single rank inc
  refine ⟨cut,h,⟨b.vertex,fun a => slot cut (b.arc a),slot cut b.river,b.distinctVertices,
    fun a c e => b.distinctArcs (h.slot_inj (b.arcStep a).1 (b.arcStep c).1 e),
    fun a e => b.river_ne_arc a (h.slot_inj b.riverStep.1 (b.arcStep a).1 e),
    h.preserve ss b.riverStep (keep ⟨_,rfl,.inl ⟨rfl,rfl,rfl⟩⟩),
    fun a => h.preserve ss (b.arcStep a) (keep ⟨_,rfl,.inr ⟨a,rfl,rfl,rfl⟩⟩)⟩⟩

theorem plain (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows W)
    (safe : WideSafe rows W) (free : BridgeFree (Before rows) 8)
    (off : ∀ i, ∀ x ∈ T i, ¬ Crossing rows W i x) :
    BridgeFree (Before (marked rows W T)) 8 := by
  intro d small
  refine ⟨fun b => ?_⟩
  obtain ⟨cut,h,⟨c⟩⟩ := trace_bridge ss meet safe free b
  let S (i) := T i ∩ (cut i).toFinset
  have eq : marked cut W T = marked cut W S := by
    funext i
    apply List.filter_congr
    intro x m
    have a := (mem_localPathBlock.mp m).1
    simp [S,a]
  rw [eq] at c
  exact (local_split (T:=S) (fun i => (h.sub i).nodup (ss i)) h.meet h.safe (h.free ss free)
    (.inl (fun i x m e => off i x (mem_inter.mp m).1
      (h.crossing ss (List.mem_toFinset.mp (mem_inter.mp m).2) e))) small).false c

end OnlineReachabilityPreservers.Bay
