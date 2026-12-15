import OnlineReachabilityPreservers.ZoneBerylJump

/-! Each start and reserved terminal identifies one rejected incidence and one later row, independently of the cutoff. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
def Reject (rows core : Fin p → List (Fin n)) (h : ℕ) (i : Fin p) (y x : Fin n) :=
  x ∈ core i ∧ Before rows i x y ∧ ∃ l, Route core y x l ∧ l.Nodup ∧ l.length ≤ h ∧ Early i l

structure Charge (rows core : Fin p → List (Fin n)) (h : ℕ) (i j : Fin p) (x y z : Fin n) : Prop where
  skip : Reject rows core h i y x
  later : i < j
  exit : Before rows j y z
  tail : Tail rows core j z

theorem Early.mono (e : Early i l) (lt : i < j) : Early j l :=
  fun r m => (e r m).trans lt

theorem impossible (free : HalfBridgeFree (Before rows) (h+3))
    (path : Route rows w z l) (nd : l.Nodup) (e : Early b l)
    (edge : Before rows b w z) (len : l.length ≤ h+2) : False := by
  have g : Guarded rows (fun r _ => r < b) w z l :=
    Interior.guard path (fun r m _ => e r m)
  obtain ⟨d,k,t,eq,early⟩ := g.bridge nd (fun m => (e _ m).false) edge (k := h+3) (by omega)
  exact free k t (by rw [eq];exact early)

variable {a : Fin p}

theorem Charge.ordered (c : Core rows core h) (free : HalfBridgeFree (Before rows) (h+3))
    (u : Charge rows core h i j x y z) (v : Charge rows core h a b x w z)
    (lt : j < b) : False := by
  obtain ⟨l,r,nd,s,e⟩ := v.skip.2.2
  have early := e.mono v.later
  by_cases hit : j ∈ l
  · obtain ⟨t,path,one,low,sub⟩ := to_tail c r nd early u.tail hit
    exact impossible free path one low v.exit ((sub.length_le.trans s).trans (by omega))
  obtain ⟨t,path,one,low,sub⟩ := jump c r nd s early (u.later.trans lt) u.skip.1 u.skip.2.1
  have miss : j ∉ t := fun m =>
    (show j ∉ l ++ [i] by simp [hit,u.later.ne.symm]) (sub.subset m)
  have clean : (t ++ [j]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨miss,one⟩)
  refine impossible free (path.append (.single u.exit)) clean ?_ v.exit ?_
  · intro k m
    rcases List.mem_append.mp m with q|q
    · exact low k q
    rwa [List.mem_singleton.mp q]
  have len := sub.length_le
  simp only [List.length_append,List.length_singleton] at len ⊢
  omega

theorem Charge.middle (c : Core rows core h) (free : HalfBridgeFree (Before rows) (h+3))
    (u : Charge rows core h i j x y z) (v : Charge rows core h a j x w z)
    (wy : Before rows j w y) : False := by
  obtain ⟨l,r,nd,s,e⟩ := v.skip.2.2
  obtain ⟨t,path,one,low,sub⟩ := jump c r nd s (e.mono v.later) u.later u.skip.1 u.skip.2.1
  apply impossible free path one low wy
  have len := sub.length_le
  simp only [List.length_append,List.length_singleton] at len
  omega

theorem Charge.unique (c : Core rows core h) (free : HalfBridgeFree (Before rows) (h+3))
    (u : Charge rows core h i j x y z) (v : Charge rows core h a b x w z) :
    i = a ∧ y = w ∧ j = b := by
  have eq : j = b := le_antisymm (le_of_not_gt (v.ordered c free u)) (le_of_not_gt (u.ordered c free v))
  subst b
  have mid : y = w := by
    by_contra ne
    rcases listBefore_total (paths := rows) (i := j) u.exit.1 v.exit.1 ne with step|step
    · exact v.middle c free u step
    exact u.middle c free v step
  subst w
  exact ⟨Classical.byContradiction fun ne => no_parallel_list_steps free (by omega) ne
    u.skip.2.1 v.skip.2.1,rfl,rfl⟩

end OnlineReachabilityPreservers.Detour.Beryl
