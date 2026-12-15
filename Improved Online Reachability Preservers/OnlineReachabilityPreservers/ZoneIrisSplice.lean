import OnlineReachabilityPreservers.ZoneIrisRim

/-! Splice an active return between the two parts of a reserved exterior route. The reserved terminal cannot occur on the active return. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.EightRanks
open Finset Detour
open SevenRanks (Base Test Last score score_ge Saved apart)
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows kept : Fin p → List (Fin n)}
  {P A B C D E R S : Fin p} {x y z u v w t : Fin n}

variable {l : List (Fin p)}

private theorem guard (h : Core rows kept) (r : Route kept x y l)
    (clear : ∀ j, w ∉ kept j) : Guarded rows (Last R w) x y l := by
  induction r with
  | nil => exact .nil _
  | @cons i x u y a e tail ih =>
    exact .cons ⟨h.lift e,fun eq => (clear i (eq ▸ e.2.1)).elim⟩ ih

theorem Core.arcBound (h : Core rows kept)
    (start : x ∈ kept P) (on : y ∈ rows P)
    (gap : Route kept x y l) (nd : l.Nodup) (off : P ∉ l) (len : l.length ≤ 4) :
    score rows (Arc rows) P x ≤ (rows P).idxOf y := by
  apply rowStartRank_le _ on
  rintro u ⟨c,f⟩ yu
  obtain ⟨z,d,w,le,zx,rim,dead,clear⟩ := h.arc start f
  have yz : Before rows P y z := ⟨on,zx.1,yu.2.2.trans_le le⟩
  obtain ⟨_,R,t,a,b,rfl,tw,pre,last,post,unique,away,size⟩ := rim
  have split := List.nodup_cons.mp unique
  have no (j) (m : j ∈ l) : j ∉ R :: (a ++ b) := by
    obtain ⟨s,hit⟩ := gap.active m
    exact apart dead hit
  have dis : ∀ i ∈ l, ∀ j ∈ P :: (b ++ a), i ≠ j := by
    rintro i hi j hj rfl
    rcases List.mem_cons.mp hj with rfl|m
    · exact off hi
    exact no i hi (List.mem_cons_of_mem _ (List.mem_append.mpr (List.mem_append.mp m).symm))
  have one : (P :: (b ++ a)).Nodup := List.nodup_cons.mpr
    ⟨fun m => away (List.mem_cons_of_mem _ (List.mem_append.mpr (List.mem_append.mp m).symm)),
      List.nodup_append_comm.mp split.2⟩
  refine h.ban tw (pre.append ((guard h gap clear).append (.cons ⟨yz,last⟩ post))) ?_ ?_ ?_
  · apply List.nodup_append_comm.mp
    rw [List.append_assoc,List.cons_append]
    exact List.nodup_append.mpr ⟨nd,one,dis⟩
  · have nr : R ∉ l := fun m => no _ m (by simp)
    simp only [List.mem_cons,List.mem_append,not_or] at away split ⊢
    exact ⟨split.1.1,nr,Ne.symm away.1,split.1.2⟩
  simp only [List.length_cons,List.length_append] at size ⊢
  omega

end OnlineReachabilityPreservers.EightRanks
