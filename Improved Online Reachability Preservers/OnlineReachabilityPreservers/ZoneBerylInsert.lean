import OnlineReachabilityPreservers.CrestCut
import OnlineReachabilityPreservers.ZoneBerylCharge

/-! Adding the last incidence in lexicographic order can create only a return with an already retained start. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Crest
variable {S T : Finset (Cell n p)}
theorem member : x ∈ view rows S i ↔ x ∈ rows i ∧ (i,x) ∈ S := by
  simp [view,fiber_mem]

def rank (rows : Fin p → List (Fin n)) (v : Cell n p) :=
  toLex (v.1,(rows v.1).idxOf v.2)

theorem away (r : Route (view rows (insert (i,y) S)) w x l) (out : i ∉ l) :
    Route (view rows S) w x l := by
  induction r with
  | nil => exact .nil _
  | @cons j w v x l step _ ih =>
    have ne : j ≠ i := fun eq => out (by simp [eq])
    have same : view rows (insert (i,y) S) j = view rows S j := by
      simp [view,fiber,ne]
    exact .cons (by simpa only [SourceAudit.BeforeIn,same] using step)
      (ih (fun m => out (List.mem_cons_of_mem _ m)))

theorem add_last (c : Core rows (view rows S) h)
    (top : ∀ v ∈ insert (i,y) S, rank rows v ≤ rank rows (i,y))
    (fails : ¬ NoCycle (view rows (insert (i,y) S)) h) :
    ∃ x, Reject rows (view rows S) h i y x := by
  let T := insert (i,y) S
  unfold NoCycle at fails
  push Not at fails
  obtain ⟨d,t,u,l,step,ret,nd,off,small⟩ := fails
  obtain ⟨j,x,z,s,xz,r,len,one,avoid,early⟩ :=
    latest (show Route (view rows T) t t (d::l) from .cons step ret)
      (List.nodup_cons.mpr ⟨off,nd⟩) (by simp)
  rw [List.length_cons] at len
  have short : s.length ≤ h := by omega
  have old := listBefore_of_sublist (c.ss j) (view_sub rows T j) xz
  have last := top (j,z) (member.mp xz.2.1).2
  have le : j ≤ i := le_of_not_gt fun lt => last.not_gt (Prod.Lex.lt_iff.mpr (.inl lt))
  have back : Route (view rows S) z x s :=
    away r (fun m => le.not_gt (early i m))
  have keep {v} (on : v ∈ view rows T j) (ne : (j,v) ≠ (i,y)) : v ∈ view rows S j :=
    member.mpr ⟨(member.mp on).1,(mem_insert.mp (member.mp on).2).resolve_left ne⟩
  have first : x ∈ view rows S j := by
    apply keep xz.1
    intro eq
    rw [← eq] at last
    exact last.not_gt (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,old.2.2⟩))
  have same : (j,z) = (i,y) := by
    by_contra ne
    exact c.clean ((listBefore_sublist_iff (c.ss j) (c.sub j) first
      (keep xz.2.1 ne)).mpr old) back one avoid short
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  exact ⟨x,first,old,s,back,one,short,early⟩

end OnlineReachabilityPreservers.Detour.Beryl
