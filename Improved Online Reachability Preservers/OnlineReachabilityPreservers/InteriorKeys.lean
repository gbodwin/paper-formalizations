import OnlineReachabilityPreservers.InteriorBridge

/-! Compare the two entries at a key by their first labels. Only the
interior of the later return can account for a collision. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {p h : ℕ} {V : Type*} [LinearOrder V] {rows : Fin p → List V}
  {i j a b c : Fin p} {x y w z v : V} {l s : List (Fin p)}

def inner (l : List (Fin p)) := l.tail.dropLast.toFinset

theorem bound (small : l.length ≤ h) : (inner l).card ≤ h-2 := by
  apply (List.toFinset_card_le _).trans
  rw [List.length_dropLast,List.length_tail]
  omega

theorem Entry.below (p : Entry rows h i j c x y z l) (r) (m : r ∈ inner l) : r < i :=
  p.early _ (List.mem_of_mem_tail (List.dropLast_subset _ (List.mem_toFinset.mp m)))

theorem Entry.same_second (p : Entry rows h i j c x y z l)
    (q : Entry rows h a j c x w v s) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) : i = a ∧ y = w ∧ z = v := by
  have six : HalfBridgeFree (Before rows) 6 := fun _ bound => free (bound.trans (by omega))
  have yw : y = w := by
    by_contra ne
    rcases listBefore_total (paths := rows) (i := j) p.last.1 q.last.1 ne with yw|wy
    · exact Crown.ordered free p.later q.later q.first p.ret p.nd p.len p.early p.safe yw
    exact Crown.ordered free q.later p.later p.first q.ret q.nd q.len q.early q.safe wy
  subst w
  refine ⟨Classical.byContradiction (fun ne =>
    no_parallel_list_steps six (by decide) ne p.first q.first), rfl, ?_⟩
  by_contra ne
  rcases listBefore_total (paths := rows) (i := j) p.last.2.1 q.last.2.1 ne with zv|vz
  · exact p.outside zv q.on
  exact q.outside vz p.on

theorem Entry.hit (p : Entry rows h i j c x y z l)
    (q : Entry rows h a b c x w v s) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (le : i ≤ a) (ne : j ≠ b) :
    i ∈ inner s ∨ j ∈ inner s := by
  have order : Before rows c z v ∨ z = v ∧ j < b := by
    by_contra neg
    have rev : Before rows c v z ∨ v = z ∧ b < j := by
      by_cases eq : z = v
      · exact .inr ⟨eq.symm,(lt_or_gt_of_ne ne).resolve_left (fun lt => neg (.inr ⟨eq,lt⟩))⟩
      exact .inl ((listBefore_total (paths := rows) p.on q.on eq).resolve_left
        (fun step => neg (.inl step)))
    rcases q.obstruction p large free (Ne.symm ne) rev with u|u
    · exact le.not_gt (p.below _ (List.mem_toFinset.mpr u))
    exact (le.trans q.later.le).not_gt (p.below _ (List.mem_toFinset.mpr u))
  exact (p.obstruction q large free ne order).imp List.mem_toFinset.mpr List.mem_toFinset.mpr

end OnlineReachabilityPreservers.Detour.Interior
