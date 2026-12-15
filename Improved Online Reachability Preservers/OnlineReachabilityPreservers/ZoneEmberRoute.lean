import OnlineReachabilityPreservers.ZoneEmberPack

/-! A return crossing a block boundary reaches every vertex of the starting block. Each arrival avoids the reserved landing. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open HalfCrossing
variable {v : Fin n}

def Safe (b : Fin p) (v : Fin n) (j : Fin p) (z : Fin n) := z = v → j < b

theorem guarded (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (absent : ∀ i, v ∉ core i) (route : Route core w y l) :
    Guarded rows (Safe b v) w y l := by
  induction route with
  | nil => exact .nil _
  | @cons i _ u _ _ step _ ih =>
    exact .cons ⟨listBefore_of_sublist (ss i) (sub i) step,
      fun e => (absent i (e ▸ step.2.1)).elim⟩ ih

theorem reach (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (absent : ∀ i, v ∉ core i) (cross : Cross core W i w h) (on : y ∈ core i)
    (eq : block core W i y = block core W i w) (b : Fin p) :
    ∃ a, Guarded rows (Safe b v) w y a ∧ a.Nodup ∧ a.length ≤ h+1 ∧
      ∀ j, core j = [] → j ∉ a := by
  obtain ⟨x,l,r,nd,off,len,m,lt⟩ := cross
  rw [← eq] at lt
  have step : Before core i x y :=
    ⟨m,on,lt_of_not_ge fun e => lt.not_ge (Nat.div_le_div_right e)⟩
  have route := r.append (.single step)
  refine ⟨l ++ [i],guarded ss sub absent route,List.nodup_append_comm.mpr
    (List.nodup_cons.mpr ⟨off,nd⟩),by simp;omega,?_⟩
  intro j empty hit
  obtain ⟨u,active⟩ := route.active hit
  exact List.ne_nil_of_mem active empty

theorem deny (free : HalfBridgeFree (Before rows) (h+4))
    (walk : Guarded rows (Safe b v) w v l) (one : l.Nodup) (miss : b ∉ l)
    (edge : Before rows b w v) (le : l.length + 1 ≤ h+4) : False := by
  obtain ⟨d,bound,B,river,last⟩ := walk.bridge one miss edge le
  exact free bound B (by rw [river];exact last rfl)

end OnlineReachabilityPreservers.Detour.Ember
