import OnlineReachabilityPreservers.FjordWalk

/-! Opposite crossings protect every comparison left inside a block.
Only the original family is required to supply these crossings. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fjord
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem no_competitor (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 8)
    {i : Fin p} {s t : Fin n} (st : Before rows i s t)
    (block : (rows i).idxOf s/W = (rows i).idxOf t/W)
    (depart : Crossing rows W i t) (arrive : Landing rows W s i)
    {l : ℕ} (short : l ≤ 7) (w : OtherRowWalk rows i s t l) : False := by
  obtain ⟨y,B,C,D,ret,low⟩ := depart
  obtain ⟨z,E,F,G,sz,high,back⟩ := arrive
  have ys : Before rows i y s := ⟨ret.1,st.1,lt_of_not_ge fun h =>
    (low.trans_eq block.symm).not_ge (Nat.div_le_div_right h)⟩
  have tz : Before rows i t z := ⟨st.2.1,sz.2.1,lt_of_not_ge fun h =>
    (block.symm.trans_lt high).not_ge (Nat.div_le_div_right h)⟩
  exact protected_step (@meet) safe free st ret ys back tz short w

theorem split (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (protect : ∀ j s t, Before (marked rows W T) j s t →
      Crossing rows W j.fst t ∧ Landing rows W s j.fst) :
    BridgeFree (Before (marked rows W T)) 8 := by
  let J := ListBlockIndex rows W
  let own : J → Fin p := Sigma.fst
  let parts := splitListPaths rows W
  have cont := splitListPaths_disjointContiguousPieces rows W
  have within (j : J) : (marked rows W T j).Sublist (parts j) := List.filter_sublist
  have move (j : J) (s t) (st : Before (marked rows W T) j s t) : Before parts j s t :=
    listBefore_of_sublist (cont.simple_of_simple_source ss j) (within j) st
  intro d bound
  refine ⟨fun b => ?_⟩
  let lift : Bridge (Before parts) d := b.mapPaths id Function.injective_id move
  obtain ⟨u,v,q,le,uv,⟨w⟩,avoid⟩ :=
    lift.exists_short_otherRowWalk_and_parent_exclusion cont ss
  have seven : BridgeFree (Before rows) 7 := fun _ h => free (by omega)
  have high : 7 ≤ q := by
    by_contra! bad
    exact (safe.noWalkSeven (@meet) seven (by omega) uv).false w
  have distinct : ∀ a, own (b.arc a) ≠ own b.river := avoid (by omega)
  have st := cont.project ss lift.riverStep
  obtain ⟨out,arr⟩ := protect _ _ _ b.riverStep
  have block := (mem_marked.mp b.riverStep.1).2.1.trans (mem_marked.mp b.riverStep.2.1).2.1.symm
  let v' (r : ℕ) := b.vertex ⟨min r (d+1),by omega⟩
  let f (r : ℕ) := own (b.arc ⟨min r d,by omega⟩)
  apply no_competitor (@meet) safe free st block out arr (by omega : d+1 ≤ 7)
  refine ⟨v',f,rfl,?_,?_⟩
  · simp [v',Fin.last]
    rfl
  intro r hr
  let a : Fin (d+1) := ⟨r,hr⟩
  have e := cont.project ss (lift.arcStep a)
  have v₁ : v' r = b.vertex a.castSucc := by simp [v',Nat.min_eq_left hr.le,a]
  have v₂ : v' (r+1) = b.vertex a.succ := by simp [v',Nat.min_eq_left hr,a,Fin.succ]
  have key : f r = own (b.arc a) := by simp [f,a,Nat.min_eq_left (show r ≤ d by omega)]
  rw [key,v₁,v₂]
  exact ⟨distinct a,e⟩

end OnlineReachabilityPreservers.Fjord
