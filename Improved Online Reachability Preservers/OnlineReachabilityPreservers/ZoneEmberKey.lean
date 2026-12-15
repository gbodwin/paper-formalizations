import OnlineReachabilityPreservers.ZoneEmberRoute

/-! The starting block and the final path determine the entire exit. If the landings agree, compare the continuation labels directly. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open HalfCrossing
variable {mid : Fin p → List (Fin n)} {v : Fin n} {c : Fin p}

theorem Exit.clash (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : HalfBridgeFree (Before rows) (h+4))
    (s : Exit rows mid core i j c y z) (t : Exit rows mid core i b c w v)
    (back : Cross core W i w h) (eq : block core W i y = block core W i w)
    (ne : j ≠ b) (ord : (z = v ∧ j < b) ∨ Before rows c z v) : False := by
  obtain ⟨a,r,nd,len,off⟩ := reach ss sub t.absent back s.active eq b
  have one : (a ++ [j]).Nodup :=
    List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨off j s.idle,nd⟩)
  have away : b ∉ a ++ [j] := by simp [off _ t.idle,ne.symm]
  rcases ord with ⟨rfl,lt⟩ | zv
  · exact deny free (r.append (.cons ⟨s.step,fun _ => lt⟩ (.nil _))) one away t.step
      (by simp; omega)
  have e : Guarded rows (Safe b v) w z (a ++ [j]) :=
    r.append (.cons ⟨s.step,fun h => (listBefore_ne zv h).elim⟩ (.nil _))
  have fresh : c ∉ a ++ [j] := by simp [off _ s.quiet,s.early.ne]
  exact deny free (e.append (.cons ⟨zv,fun _ => t.early⟩ (.nil _)))
    (List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,one⟩))
    (by simp [off _ t.idle,ne.symm,t.early.ne']) t.step (by simp;omega)

theorem Exit.unique (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (part : ∀ i, (core i).Sublist (mid i))
    (free : HalfBridgeFree (Before rows) (h+4))
    (s : Exit rows mid core i j c y z) (t : Exit rows mid core i b c w v)
    (left : Cross core W i y h) (right : Cross core W i w h)
    (eq : block core W i y = block core W i w) : y = w ∧ j = b ∧ z = v := by
  have same : j = b := by
    by_contra diff
    by_cases hit : z = v
    · rcases lt_or_gt_of_ne diff with lt|lt
      · exact s.clash ss sub free t right eq diff (.inl ⟨hit,lt⟩)
      exact t.clash ss sub free s left eq.symm (Ne.symm diff) (.inl ⟨hit.symm,lt⟩)
    rcases listBefore_total (paths := rows) s.land t.land hit with e|e
    · exact s.clash ss sub free t right eq diff (.inr e)
    exact t.clash ss sub free s left eq.symm (Ne.symm diff) (.inr e)
  subst b
  refine ⟨?_,rfl,?_⟩
  · by_contra ne
    rcases listBefore_total (paths := mid) ((part i).subset s.active)
      ((part i).subset t.active) ne with yw|wy
    · exact s.first yw t.meet
    exact t.first wy s.meet
  by_contra ne
  rcases listBefore_total (paths := rows) s.step.2.1 t.step.2.1 ne with zv|vz
  · exact s.last zv t.land
  exact t.last vz s.land

end OnlineReachabilityPreservers.Detour.Ember
