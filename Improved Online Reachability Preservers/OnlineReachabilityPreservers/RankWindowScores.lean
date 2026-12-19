import OnlineReachabilityPreservers.RankWindowExternal

/-! Exact scores on the tail of the main row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows.Plan
open Finset
variable {g : Plan} {x y : g.V}

theorem arc_witness (g : Plan) (j : Fin g.t) :
    RowArcStart g.rows g.main (g.high j) (g.low j) := by
  have lt := g.far j
  have e : g.Step g.main (g.low j) (g.high j) := main_step.mpr
    (show g.a j < g.m+j.val ∧ g.m+j.val < g.m+g.t by omega)
  refine ⟨e,g.left j,g.right j,g.sink j,?_,?_,.inl ⟨(left_step j).mpr ⟨rfl,rfl⟩,
    (right_step j).mpr ⟨rfl,rfl⟩,?_⟩⟩
  · exact fun h => (show 4*g.t ≠ j.val by omega) (congrArg Fin.val h)
  · exact fun h => (show 4*g.t ≠ g.t+j.val by omega) (congrArg Fin.val h)
  · exact (show j.val < g.t+j.val by omega)

theorem early_witness (g : Plan) (j : Fin g.t) :
    RowEarlyStart g.rows g.main (g.high j) (g.prev j) := by
  have lt := g.far j
  have e : g.Step g.main (g.prev j) (g.high j) := main_step.mpr
    (show g.m+j.val-1 < g.m+j.val ∧ g.m+j.val < g.m+g.t by omega)
  refine ⟨e,g.out j,g.back j,g.mid j,?_,?_,(out_step j).mpr ⟨rfl,rfl⟩,
    (back_step j).mpr ⟨rfl,rfl⟩,?_⟩
  · exact fun h => (show 4*g.t ≠ 2*g.t+j.val by omega) (congrArg Fin.val h)
  · exact fun h => (show 4*g.t ≠ 3*g.t+j.val by omega) (congrArg Fin.val h)
  · exact (show 3*g.t+j.val < 4*g.t by omega)

theorem arc_score {j : Fin g.t} (eq : y.val = g.m+j.val) :
    rowStartRank g.rows g.main (RowArcStart g.rows g.main y) = g.a j := by
  have e : y = g.high j := Fin.ext eq
  have hit := g.arc_witness j
  rw [e]
  have id : (g.rows g.main).idxOf (g.low j) = g.a j := g.rank hit.1.1
  refine le_antisymm ?_ (id ▸ le_rowStartRank _ hit.1.1 hit)
  rw [← id]
  apply rowStartRank_le _ hit.1.1
  rintro z ⟨step,r,s,t,pr,ps,⟨u,v,_⟩|⟨u,v,_⟩⟩ zz
  · obtain ⟨k,lo,hi⟩ := common step pr ps u v
    have : g.m+j.val = g.m+k.val := hi
    have jk : j = k := by omega
    subst k
    exact listBefore_ne zz (Fin.ext lo.symm)
  exact no_predecessor step pr ps u v

theorem early_score {j : Fin g.t} (eq : y.val = g.m+j.val) :
    rowStartRank g.rows g.main (RowEarlyStart g.rows g.main y) = y.val-1 := by
  have e : y = g.high j := Fin.ext eq
  have hit := g.early_witness j
  rw [e]
  have id : (g.rows g.main).idxOf (g.prev j) = (g.high j).val-1 := g.rank hit.1.1
  rw [← id]
  refine le_antisymm (rowStartRank_le _ hit.1.1 ?_) (le_rowStartRank _ hit.1.1 hit)
  rintro z ⟨step,r,s,t,_,ps,u,v,_⟩ zz
  have := returning ((g.on_spine z).mp step.1) ps u v
  have lt := (main_step.mp zz).1
  change g.m+j.val-1 < z.val at lt
  change z.val+1 = g.m+j.val at this
  omega

end OnlineReachabilityPreservers.RankWindows.Plan
