import OnlineReachabilityPreservers.HarborRecover

/-! Each return has its own vertex labels. All successors of the middle vertex
on the second path are visible for this return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Beacon
open Arc (Clear cross)
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V} {f : I → Fin 2} {g g₂ : V → Fin 2} {h : ℕ}

private theorem four (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (p : Seen rows f g h i j x y z) (q : Seen rows f g₂ h a b x w z) (ia : i ≠ a) (bj : b < j) :
    False := by
  have six : HalfBridgeFree (Before rows) 6 := fun _ size => free (size.trans (by omega))
  have ib := cross six q.lt p.first q.first q.last.1 q.clear
  have aj := cross six p.lt q.first p.first p.last.1 p.clear
  exact reject free p.rev p.start p.finish p.lt p.endOn p.last (t := [a,b])
    (.cons ⟨q.first,fun eq => (listBefore_ne q.last eq).elim⟩
      (.cons ⟨q.last,fun _ => bj⟩ (.nil _))) (by simp) (by simp [q.lt.ne])
    (by simp [aj.symm,bj.ne.symm]) (by simp [ia.symm,ib.symm,q.start,q.finish])

private theorem sameFirst (free : HalfBridgeFree (Before rows) (h+4))
    (p : Seen rows f g h i j x y z) (q : Seen rows f g₂ h i b x w z) (yw : Before rows i y w) :
    False := by
  have jb : j ≠ b := by
    rintro rfl
    rcases listBefore_total (paths := rows) (i := j) p.last.1 q.last.1 (listBefore_ne yw) with h|h
    · exact p.clear h yw.2.1
    exact q.clear h yw.1
  exact triangle free (q.rev.inward p.first) q.start q.finish p.finish q.lt p.lt.ne.symm jb
    q.endOn yw q.last p.last

theorem equal_end (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (p : Seen rows f g h i j x y z) (q : Seen rows f g₂ h a b x w z)
    (avoid : ∀ {v}, Before rows j y v → g v = 1)
    (avoid₂ : ∀ {v}, Before rows b w v → g₂ v = 1) :
    i = a ∧ y = w ∧ j = b := by
  have eq : y = w := by
    by_contra diff
    by_cases ia : i = a
    · subst a
      rcases listBefore_total (paths := rows) (i := i) p.first.2.1 q.first.2.1 diff with h|h
      · exact sameFirst free p q h
      exact sameFirst free q p h
    by_cases jb : j = b
    · subst b
      rcases listBefore_total (paths := rows) (i := j) p.last.1 q.last.1 diff with h|h
      · exact triangle free p.rev p.start p.finish q.start p.lt (Ne.symm ia) q.lt.ne
          (avoid h) p.first h q.first
      exact triangle free q.rev q.start q.finish p.start q.lt ia p.lt.ne
        (avoid₂ h) q.first h p.first
    rcases lt_or_gt_of_ne jb with h|h
    · exact four large free q p (Ne.symm ia) h
    exact four large free p q ia h
  subst w
  exact ⟨Classical.byContradiction fun ne => no_parallel_list_steps free (by omega) ne p.first q.first,
    rfl,Classical.byContradiction fun ne => no_parallel_list_steps free (by omega) ne p.last q.last⟩

end OnlineReachabilityPreservers.Detour.Twin
