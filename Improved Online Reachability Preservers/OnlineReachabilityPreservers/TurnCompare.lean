import OnlineReachabilityPreservers.TurnFamily

/-! Compare the two tests on exactly the same incidence sets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {r e : ℕ} {C : Finset (I × V)}

private theorem at_latest {i j k : I} {x y z : V} (ji : j < i) (ki : k < i) (jk : j ≠ k)
    (xy : Before rows i x y) (yz : Before rows j y z) (zx : Before rows k z x)
    (second : BothTurns rows (4*r+5) j y z) (third : BothTurns rows (4*r+5) k z x)
    (cells : C = {(i,x),(i,y),(j,y),(j,z),(k,z),(k,x)}) : LoadedTriangle rows r C := by
  obtain ⟨g,good,apart⟩ := through_family ji.ne' ki.ne' jk xy yz zx third.1 second.1 (r+1) le_rfl
  refine ⟨i,j,k,x,y,z,xy,yz,zx,jk,ji,ki,cells,g,?_,?_⟩
  · intro l
    obtain ⟨river,start,last,_,_,final⟩ := good l
    exact ⟨river,start,last,by rw [final]; simp⟩
  intro l m diff u v eq
  rcases (good l).row u with on|one
  · exact on
  rcases (good m).row v with on|two
  · exact eq.symm ▸ on
  exact (disjoint_left.mp (apart l m diff).1 one (eq.symm ▸ two)).elim

theorem SixTurns.loaded (s : SixTurns rows (4*r+5) C) : LoadedTriangle rows r C := by
  obtain ⟨i,j,k,x,y,z,ij,ik,jk,xy,yz,zx,a,b,c,rfl⟩ := s
  rcases lt_or_gt_of_ne ij with h|h
  · rcases lt_or_gt_of_ne jk with l|l
    · exact at_latest (h.trans l) l ij zx xy yz a b (by ext; simp; tauto)
    exact at_latest l h ik.symm yz zx xy c a (by ext; simp; tauto)
  rcases lt_or_gt_of_ne ik with l|l
  · exact at_latest l (h.trans l) ij zx xy yz a b (by ext; simp; tauto)
  exact at_latest h l jk xy yz zx b c rfl

theorem FewLoaded.fewTurns (few : FewLoaded rows r e) : FewTurns rows (4*r+5) e := by
  rintro ⟨g,good,apart⟩
  exact few ⟨g,fun l => (good l).loaded,apart⟩

end OnlineReachabilityPreservers.Detour
