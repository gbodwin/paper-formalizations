import OnlineReachabilityPreservers.ZoneDuneReach

/-! Comparing landings on a common terminal path forces a unique starting vertex per block. All returning labels remain separate from the two reserves. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

variable {W : ℕ} {c : Fin p} {v : Fin n}

theorem Ticket.ordered (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5))
    (s : Ticket rows core W h i j c y z) (t : Ticket rows core W h i b c w v)
    (eq : block core W i y = block core W i w)
    (le : (rows c).idxOf z ≤ (rows c).idxOf v) : y = w := by
  by_cases same : j = b
  · subst b
    exact s.same ss sub free t eq
  obtain ⟨a,r,nd,len,off⟩ := reach ss sub t.cross s.on eq.symm
  have go := r.append (.single s.step)
  have one : (a ++ [j]).Nodup :=
    List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨off _ s.idle,nd⟩)
  have away : b ∉ a ++ [j] := by simp [off _ t.idle,Ne.symm same]
  exfalso
  rcases le.eq_or_lt with e|e
  · obtain rfl := (List.idxOf_inj s.terminal).mp e
    exact go.forbidden one away t.step (by simp;omega) free
  have last : Before rows c z v := ⟨s.terminal,t.terminal,e⟩
  have fresh : c ∉ a ++ [j] := by simp [off _ s.quiet,Ne.symm s.single.1]
  exact (go.append (.single last)).forbidden
    (List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,one⟩))
    (by simp [t.single.1,off _ t.idle,Ne.symm same]) t.step (by simp;omega) free

theorem Ticket.unique (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5))
    (s : Ticket rows core W h i j c y z) (t : Ticket rows core W h i b c w v)
    (eq : block core W i y = block core W i w) : y = w := by
  rcases le_total ((rows c).idxOf z) ((rows c).idxOf v) with le|le
  · exact s.ordered ss sub free t eq le
  exact (t.ordered ss sub free s eq.symm le).symm

end OnlineReachabilityPreservers.Detour.Dune
