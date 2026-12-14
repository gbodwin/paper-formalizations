import OnlineReachabilityPreservers.LastArcColors
import OnlineReachabilityPreservers.TwinSelect

/-! Count all short returns, irrespective of the arrival order on the
return itself. The two continuation labels decrease strictly. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour OrderedExpansion HalfCrossing
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows kept : Fin p → List (Fin n)}
  {i j a b c : Fin p} {x y z u v : Fin n} {l s : List (Fin p)}

structure Record (rows : Fin p → List (Fin n)) (h : ℕ)
    (i j a : Fin p) (x y z : Fin n) (l : List (Fin p)) : Prop where
  first : Before rows i x y
  mid : Before rows j y z
  on : z ∈ rows a
  down : j < i
  endLt : a < j
  back : Guarded rows (fun _ w => w ≠ z) y x l
  simple : l.Nodup
  size : l.length ≤ h
  skip : a ∉ l
  clear : j ∉ l
  front : Arc.Clear rows j i y
  exitClear : Arc.Clear rows a j z
  miss : x ∉ rows j
  avoid : y ∉ rows a

variable (ok : HalfBridgeFree (Before rows) (h+4))
  (r : Record rows h i j a x y z l) (t : Record rows h b c a x u v s)
include ok r

theorem same (q : Record rows h b j a x u v s) :
    i = b ∧ y = u ∧ z = v := by
  have eq : y = u := by
    by_contra ne
    have ib : i ≠ b := by
      rintro rfl
      rcases listBefore_total (paths := rows) r.first.2.1 q.first.2.1 ne with e|e
      · exact r.front e q.mid.1
      exact q.front e r.mid.1
    rcases listBefore_total (paths := rows) r.mid.1 q.mid.1 ne with e|e
    · exact ok (by omega) (threeListBridge r.down.ne' ib.symm q.down.ne' r.first e q.first) q.down
    exact ok (by omega) (threeListBridge q.down.ne' ib r.down.ne' q.first e r.first) r.down
  subst u
  refine ⟨?_,rfl,?_⟩
  · by_contra ne
    exact no_parallel_list_steps ok (by omega) ne r.first q.first
  by_contra ne
  rcases listBefore_total (paths := rows) r.mid.2.1 q.mid.2.1 ne with e|e
  · exact r.exitClear e q.on
  exact q.exitClear e r.on

include t in
theorem conflict (diff : j ≠ c) (first : i ∉ s) (next : j ∉ s)
    (order : (z = v ∧ j < c) ∨ Before rows a z v) : False := by
  have ic : i ≠ c := fun e => t.miss (e ▸ r.first.1)
  have yv : y ≠ v := fun e => r.avoid (e.symm ▸ t.on)
  let G (m : Fin p) (q : Fin n) := q = v → m < c
  have left : Guarded rows G u x s :=
    t.back.mono (fun _ _ _ e => e) (fun _ _ ne e => (ne e).elim)
  have right : Guarded rows G x y [i] := .cons ⟨r.first,fun e => (yv e).elim⟩ (.nil _)
  have nd : (s ++ [i,j]).Nodup := List.nodup_append_comm.mpr (by
    simp [first,next,r.down.ne',t.simple])
  have off : c ∉ s ++ [i,j] := by simp [t.clear,ic.symm,diff.symm]
  rcases order with ⟨rfl,lt⟩|step
  · have tail : Guarded rows G y z [j] := .cons ⟨r.mid,fun _ => lt⟩ (.nil _)
    obtain ⟨d,bound,bridge,eq,early⟩ := (left.append (right.append tail)).bridge nd off t.mid
      (by simp; have := t.size; omega : (s ++ [i,j]).length+1 ≤ h+4)
    exact ok bound bridge (by rw [eq]; exact early rfl)
  have trail : Guarded rows G y v [j,a] :=
    .cons ⟨r.mid,fun e => (listBefore_ne step e).elim⟩
      (.cons ⟨step,fun _ => t.endLt⟩ (.nil _))
  have clean : (s ++ [i,j,a]).Nodup := List.nodup_append_comm.mpr (by
    simp [first,next,t.skip,r.down.ne',r.endLt.ne',(r.endLt.trans r.down).ne',t.simple])
  have miss : c ∉ s ++ [i,j,a] := by simp [t.clear,ic.symm,diff.symm,t.endLt.ne']
  obtain ⟨d,bound,bridge,eq,early⟩ := (left.append (right.append trail)).bridge clean miss t.mid
    (by simp; have := t.size; omega : (s ++ [i,j,a]).length+1 ≤ h+4)
  exact ok bound bridge (by rw [eq]; exact early rfl)

end OnlineReachabilityPreservers.DescendingReturn
