import OnlineReachabilityPreservers.OrderedTrail

/-! The terminal-label count never uses a triangle exclusion.
Here are the two trail operations with just the hypotheses they need,
so that the same argument applies at cutoff six. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset Detour OrderedExpansion
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
variable {l r : ℕ} {F H : List ℕ}

structure Support (rows kept : Fin p → List (Fin n)) (k : ℕ) : Prop where
  lift : ∀ ⦃i x y⦄, Before kept i x y → Before rows i x y
  one : HalfCrossing.Unique kept
  free : HalfBridgeFree (Before rows) k

theorem Support.go (base : Support rows kept k) (e : Before kept i x y) (off : y ≠ t) :
    Trail rows mid kept t x y [i.val+2] 1 := by
  intro _
  exact ⟨[i],.cons ⟨base.lift e,off⟩ (.nil _),by simp,le_rfl,by simp [active (mid := mid) e.1]⟩

theorem clash (path : Trail rows mid kept t x y F l) (base : Support rows kept k)
    (finish : Before kept j y t) (river : Before kept i x t) (early : j < i)
    (small : l+2 ≤ k) (ok : ((i.val+2) :: (j.val+2) :: F).Nodup) : False := by
  obtain ⟨out,nd⟩ := List.nodup_cons.mp ok
  obtain ⟨avoid,simple⟩ := List.nodup_cons.mp nd
  obtain ⟨a,walk,clean,len,labels⟩ := path simple
  have off : i ∉ a := fun mem => out (List.mem_cons_of_mem _ (by
    have h := labels i mem
    rwa [active river.1] at h))
  have last : j ∉ a := fun mem => by
    have h := labels j mem
    rw [active finish.1] at h
    exact avoid h
  let G (q : Fin p) (w : Fin n) := w = t → q < i
  have left : Guarded rows G x y a :=
    walk.mono (fun _ _ _ e => e) (fun _ _ ne eq => (ne eq).elim)
  have right : Guarded rows G y t [j] := .cons ⟨base.lift finish,fun _ => early⟩ (.nil _)
  have na : (a ++ [j]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨last,clean⟩)
  obtain ⟨d,le,b,id,final⟩ := (left.append right).bridge na (by simp [off,early.ne'])
    (base.lift river) (by simp only [List.length_append,List.length_singleton]; omega :
      (a ++ [j]).length+1 ≤ k)
  exact base.free le b (by rw [id]; exact final rfl)

end OnlineReachabilityPreservers.NarrowBudget
