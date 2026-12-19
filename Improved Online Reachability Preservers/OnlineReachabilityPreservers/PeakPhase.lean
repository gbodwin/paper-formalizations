import OnlineReachabilityPreservers.PeakSpan
import OnlineReachabilityPreservers.HalfSixShiftPhaseAverage
import OnlineReachabilityPreservers.DiamondPred

/-! Only one crossing event is needed per position, even when the
return witnesses have different landing positions. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

variable {i : Fin p} {m z v : Fin n} {W : ℕ}

theorem covered (nd : (rows i).Nodup) (mz : Before rows i m z)
    {d e : Fin p} (id' : i ≠ d) (ie : i ≠ e) (de : d ≠ e)
    (zv : Before rows d z v) (vm : Before rows e v m) :
    (rows i).idxOf z - (span rows z i + 1) ≤ (rows i).idxOf m := by
  let a := (rows i).idxOf m + 1
  let k := (rows i).idxOf z - a
  have lo : a ≤ (rows i).idxOf z := mz.2.2
  have fit : a+k ≤ (rows i).length :=
    (Nat.add_sub_of_le lo).le.trans (List.idxOf_le_length)
  obtain ⟨f,hf⟩ := Detour.interval_embedding _ nd fit
  have h : k ≤ span rows z i := by
    rw [← Fintype.card_fin k,← card_univ]
    apply card_le_card_of_injOn f
    · intro t _
      obtain ⟨on,eq⟩ := hf t
      apply mem_filter.mpr
      exact ⟨mem_univ _,⟨on,mz.2.1,by omega⟩,v,m,d,e,de,id'.symm,ie.symm,zv,vm,
        mz.1,on,by unfold a at eq;omega⟩
    exact f.injective.injOn
  unfold k a at h
  omega

abbrev crosses (rows : Fin p → List (Fin n)) (r : Fin W) (i : Fin p) (z : Fin n) :=
  ((rows i).idxOf z - (span rows z i+1)+r.val)/W ≠ ((rows i).idxOf z+r.val)/W

theorem phases (rows : Fin p → List (Fin n)) (pos : 0 < W) (i : Fin p) (z : Fin n) :
    (univ.filter fun r : Fin W => crosses rows r i z).card ≤ span rows z i+1 := by
  unfold crosses
  have cnt := phasedComparison_crossing_count pos (Nat.sub_le ((rows i).idxOf z) (span rows z i+1))
  apply le_trans cnt.le
  exact le_trans (min_le_right ..) (by omega)

theorem same (nd : (rows i).Nodup) (mz : Before rows i m z)
    {d e : Fin p} (id' : i ≠ d) (ie : i ≠ e) (de : d ≠ e)
    (zv : Before rows d z v) (vm : Before rows e v m)
    {r : Fin W} (h : ¬ crosses rows r i z) :
    ((rows i).idxOf m+r.val)/W = ((rows i).idxOf z+r.val)/W := by
  apply le_antisymm (Nat.div_le_div_right (Nat.add_le_add_right mz.2.2.le _))
  exact (not_ne_iff.mp h).ge.trans
    (Nat.div_le_div_right (Nat.add_le_add_right (covered nd mz id' ie de zv vm) _))

end OnlineReachabilityPreservers.PeakCount
