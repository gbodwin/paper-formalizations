import OnlineReachabilityPreservers.LedgerFull

/-! At a join, only one later row can turn back into the first row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V}

def Clear (rows : I → List V) (i j : I) (y : V) : Prop :=
  ∀ ⦃z⦄, Before rows j y z → z ∉ rows i

theorem exception [Fintype I] (free : HalfBridgeFree (Before rows) 6) (i : I) (y : V) :
    ∃ E : Finset I, E.card ≤ 1 ∧ ∀ j, i < j → j ∉ E → Clear rows i j y := by
  classical
  let E := univ.filter fun j => i < j ∧ ∃ u ∈ rows i, Before rows j y u
  refine ⟨E,card_le_one.mpr ?_,fun j ij off u yu m =>
    off (mem_filter.mpr ⟨mem_univ _,ij,u,m,yu⟩)⟩
  intro a ha b hb
  obtain ⟨ia,u,m,yu⟩ := (mem_filter.mp ha).2
  obtain ⟨ib,v,l,yv⟩ := (mem_filter.mp hb).2
  by_contra ab
  by_cases same : u = v
  · subst v
    exact no_parallel_list_steps free (by decide) ab yu yv
  rcases listBefore_total (paths := rows) m l same with uv|vu
  · exact free (by decide) (threeListBridge ia.ne.symm (Ne.symm ab) ib.ne.symm yu uv yv) ib
  exact free (by decide) (threeListBridge ib.ne.symm ab ia.ne.symm yv vu yu) ia

theorem cross (free : HalfBridgeFree (Before rows) 6)
    (ab : a < b) (xy : Before rows i x y) (xw : Before rows a x w)
    (join : w ∈ rows b) (clear : Clear rows a b w) : i ≠ b := by
  rintro rfl
  have on := join
  rcases listBefore_total (paths := rows) xy.1 on (listBefore_ne xw) with xw'|wx
  · exact no_parallel_list_steps free (by decide) ab.ne xw xw'
  exact clear wx xw.1

end OnlineReachabilityPreservers.Detour.Arc
