import OnlineReachabilityPreservers.ZoneBerylClip

/-! A protected predecessor replaces a vertex in the counting key. The two arrivals on it need not coincide. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {a r : Fin p} {v : Fin n}

structure Record (rows core : Fin p → List (Fin n)) (h : ℕ)
    (i j r : Fin p) (x y z : Fin n) : Prop extends Charge rows core h i j x y z where
  clear : Arc.Clear rows i j y
  reserved : core r = []
  on : z ∈ rows r
  prev : r < j
  external : Arc.Clear rows r j z
  absent : y ∉ rows r

theorem Record.out (u : Record rows core h i j r x y z)
    (free : HalfBridgeFree (Before rows) (h+4)) : x ∉ rows j := by
  intro on
  rcases listBefore_total (paths := rows) (i := j) on u.exit.1 (listBefore_ne u.skip.2.1) with l|l
  · exact no_parallel_list_steps free (by omega) u.later.ne u.skip.2.1 l
  exact u.clear l u.skip.2.1.1

theorem Record.same (c : Core rows core h) (free : HalfBridgeFree (Before rows) (h+4))
    (u : Record rows core h i j r x y z) (q : Record rows core h a j r x w v) :
    i = a ∧ y = w ∧ z = v := by
  have eq : z = v := by
    by_contra ne
    rcases listBefore_total (paths := rows) (i := j) u.exit.2.1 q.exit.2.1 ne with zv|vz
    · exact u.external zv q.on
    exact q.external vz u.on
  subst v
  have small : HalfBridgeFree (Before rows) (h+3) := fun _ k => free (by omega)
  exact (u.toCharge.unique c small q.toCharge).imp_right (fun h => ⟨h.1,rfl⟩)

def Safe (b : Fin p) (v : Fin n) (i : Fin p) (y : Fin n) := y = v → i < b

theorem enter (c : Core rows core h) (u : Record rows core h i j r x y z)
    (route : Route core w x l) (nd : l.Nodup) (len : l.length ≤ h) (early : Early b l)
    (yv : y ≠ v) :
    ∃ t, Guarded rows (Safe b v) w y t ∧ t.Nodup ∧ t.Sublist (l ++ [i]) := by
  by_cases low : i < b
  · obtain ⟨t,path,one,e,sub⟩ := jump c route nd len early low u.skip.1 u.skip.2.1
    exact ⟨t,Interior.guard path (fun j m _ _ => e j m),one,sub⟩
  have off : i ∉ l := fun m => low (early i m)
  have path : Guarded rows (Safe b v) w x l :=
    Interior.guard (route.lift c.ss c.sub) (fun j m _ _ => early j m)
  exact ⟨_,path.append (.cons ⟨u.skip.2.1,fun e => (yv e).elim⟩ (.nil _)),
    List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨off,nd⟩),.refl _⟩

end OnlineReachabilityPreservers.Detour.Beryl
