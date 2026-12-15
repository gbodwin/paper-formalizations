import OnlineReachabilityPreservers.ZoneCitrineRecord

/-! A start vertex and a terminal row determine the offending incidence, the continuation and the landing. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {a c : Fin p} {u v : Fin n}

theorem Record.ordered (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5))
    (r : Record rows core h i j c u y z) (q : Record rows core h a b c u w v)
    (ord : (rows c).idxOf z ≤ (rows c).idxOf v) : j = b := by
  by_contra ne
  obtain ⟨s,path,nd,len,active⟩ := r.reach ss sub free q
  have out : j ∉ s := fun m => active _ m r.idle
  have off : b ∉ s := fun m => active _ m q.idle
  have idle : c ∉ s := fun m => active _ m r.quiet
  have way := path.append (.single r.last)
  have clean : (s ++ [j]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨out,nd⟩)
  rcases ord.eq_or_lt with eq|lt
  · have same := (List.idxOf_inj r.landing).mp eq
    subst v
    exact way.forbidden clean (by simp [off,Ne.symm ne]) q.last (by simp;omega) free
  have step : Before rows c z v := ⟨r.landing,q.landing,lt⟩
  have full := way.append (.single step)
  have one : (s ++ [j] ++ [c]).Nodup := List.nodup_append_comm.mpr
    (List.nodup_cons.mpr ⟨by simp [idle,r.final.1.symm],clean⟩)
  exact full.forbidden one (by simp [off,Ne.symm ne,q.final.1]) q.last (by simp;omega) free

theorem Record.unique (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5))
    (r : Record rows core h i j c u y z) (q : Record rows core h a b c u w v) :
    i = a ∧ y = w ∧ j = b ∧ z = v := by
  have eq : j = b := (le_total _ _).elim (r.ordered ss sub free q)
    (fun e => (q.ordered ss sub free r e).symm)
  subst b
  obtain ⟨i',y',z'⟩ := r.same free q
  exact ⟨i',y',rfl,z'⟩

end OnlineReachabilityPreservers.Detour.Citrine
