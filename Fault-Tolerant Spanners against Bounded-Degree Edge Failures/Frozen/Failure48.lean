prelude
import Historic48
namespace Gap48
open JointCover Corridor Event38 PairLaw
variable {b L n c W a T P Q : Nat}
def Possible (v : Fin n → V b L) (c : Nat) (f : LocalGraph.State n) :=
  ∃ H p, LocalGraph.Mapped id v (edges b L) f H c p

theorem whole (p : 0<b) :
    Bounds.Neighborhood id (edges b L) [()] (fun _ => vs b L) 1 13 := by
  refine ⟨by simp,fun _ => clean,?_,?_,?_,?_⟩
  · intro _;rw [order];omega
  · exact fun _ _ => ⟨(),by simp,full _,full _⟩
  · intro v;simp [full]
  · intro _ _ x _ y _
    exact Relay.climbCorridor (n:=12) p (by omega)

theorem barrier {v : Fin n → V b L} (surj : ∀ z, ∃ i, v i = z)
    {f : LocalGraph.State n} (good : UnitRouter f T)
    (lo : ∀ i, 1 ≤ load id (LocalGraph.graph f) i)
    (bad : b*b*(c*Duo47.cost n T)<L) : ¬ Possible v c f := by
  rintro ⟨H,p,he⟩
  let lift z := Classical.choose (surj z)
  have u : WalkMix.RoutesAll f 1 (40*T) 64 :=
    fun A _ g ds nd hd => good A g ds nd (fun t x => Nat.le_trans (hd t x) (lo x))
  have R := Pad.project_router v lift (phys:=@id (E b L)) (sv:=fun _=>true)
    (fun z _=>⟨rfl,Classical.choose_spec (surj z)⟩) (Nat.le_refl _) (Nat.le_refl _)
    (WalkMix.router u (Pad.via lift id))
  obtain ⟨plan,legal,num,cg⟩ := R (demand b L) (by simp [JointCover.inside]) Relay.light
  have hp : Routes id (Pad.via v id) (demand b L) (LocalGraph.graph f) 1 _ _ plan :=
    ⟨legal,fun e h => Nat.le_trans (by simpa [hit] using summand h (hit e)) (num e),cg⟩
  obtain ⟨jobs,counts,costs⟩ := lift_routes he hp
  have sub : (LocalGraph.graph f).flatMap p ⊆ edges b L := by
    intro e hm
    obtain ⟨a,ha,hp⟩:=List.mem_flatMap.mp hm
    exact (he.1 _ ha).2.2 _ hp
  apply Nat.not_le_of_lt bad
  rw [←Nat.mul_one L]
  apply Relay.physical (p:=liftPlan p plan) (R:=(40*T+40*T)*H)
  exact ⟨fun j hj => ⟨(jobs j hj).1,(jobs j hj).2.1,fun _ h => sub ((jobs j hj).2.2 _ h)⟩,
    counts,costs⟩

theorem window_failure {v : Fin n → V b L} (surj : ∀ z, ∃ i, v i = z)
    (w : Window n n W a T P Q) (bad : b*b*(c*Duo47.cost n T)<L) :
    Branch38.risk (ER n P Q) (fun f => Ready W a T f ∧ ¬ Possible v c f) 1 (n^5) := by
  rw [← List.map_id (l:=ER n P Q)]
  exact Duo47.map_risk (virtual w) fun _ r =>
    ⟨r,barrier surj r.every (fun x => Nat.le_trans r.pos (r.low x)) bad⟩
end Gap48
