import OnlineReachabilityPreservers.ZoneDuneSecond

/-! A crossing reaches every vertex of its starting block along active paths. This prevents distinct starts in that block from using the same reserved continuation. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

variable {W : ℕ}

theorem reach (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (cross : Cross core W i w h) (on : y ∈ core i)
    (eq : block core W i w = block core W i y) :
    ∃ a, Route rows w y a ∧ a.Nodup ∧ a.length ≤ h+1 ∧
      ∀ j, core j = [] → j ∉ a := by
  obtain ⟨x,l,r,nd,off,len,m,lt⟩ := cross
  rw [eq] at lt
  have step : Before core i x y :=
    ⟨m,on,lt_of_not_ge fun e => lt.not_ge (Nat.div_le_div_right e)⟩
  have route := r.append (.single step)
  refine ⟨l ++ [i],route.lift ss sub,List.nodup_append_comm.mpr
    (List.nodup_cons.mpr ⟨off,nd⟩),by simp;omega,?_⟩
  intro j empty hit
  obtain ⟨v,active⟩ := route.active hit
  exact List.ne_nil_of_mem active empty

structure Ticket (rows core : Fin p → List (Fin n)) (W h : ℕ) (i j c : Fin p)
    (y z : Fin n) : Prop where
  on : y ∈ core i
  cross : Cross core W i y h
  step : Before rows j y z
  terminal : z ∈ rows c
  single : Single rows j c z
  idle : core j = []
  quiet : core c = []

variable {c : Fin p} {v : Fin n}

theorem Ticket.same (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5))
    (s : Ticket rows core W h i j c y z) (t : Ticket rows core W h i j c w v)
    (eq : block core W i y = block core W i w) : y = w := by
  by_contra different
  rcases listBefore_total (paths := rows) s.step.1 t.step.1 different with e|e
  · obtain ⟨_,r,nd,len,off⟩ := reach ss sub s.cross t.on eq
    exact r.forbidden nd (off j s.idle) e (by omega) free
  obtain ⟨_,r,nd,len,off⟩ := reach ss sub t.cross s.on eq.symm
  exact r.forbidden nd (off j s.idle) e (by omega) free

end OnlineReachabilityPreservers.Detour.Dune
