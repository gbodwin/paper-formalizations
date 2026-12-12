import OnlineReachabilityPreservers.ArcContest

/-! Two visible routes with the same endpoints agree, even on nonlinear inputs. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b : I} {x y z w : V} {f : I → Fin 2}

structure Seen (rows : I → List V) (f : I → Fin 2) (i j : I) (x y z : V) : Prop where
  first : Before rows i x y
  last : Before rows j y z
  lt : i < j
  clear : Clear rows i j y
  start : f i = 1
  finish : f j = 1
  rev : Reverse rows f i x y

private theorem four (free : HalfBridgeFree (Before rows) 6)
    (p : Seen rows f i j x y z) (q : Seen rows f a b x w z) (ia : i ≠ a) (bj : b < j) :
    False := by
  have ib := cross free q.lt p.first q.first q.last.1 q.clear
  have aj := cross free p.lt q.first p.first p.last.1 p.clear
  exact reject free p.rev p.start p.finish p.lt p.clear p.last p.first.1 (t := [a,b])
    (.cons ⟨q.first,fun eq => (listBefore_ne q.last eq).elim⟩
      (.cons ⟨q.last,fun _ => bj⟩ (.nil _))) (by simp) (by simp [q.lt.ne])
    (by simp [aj.symm,bj.ne.symm]) (by simp [ia.symm,ib.symm,q.start,q.finish])

private theorem sameFirst (free : HalfBridgeFree (Before rows) 6)
    (p : Seen rows f i j x y z) (q : Seen rows f i b x w z) (yw : Before rows i y w) :
    False := by
  have jb : j ≠ b := by
    rintro rfl
    rcases listBefore_total (paths := rows) (i := j) p.last.1 q.last.1 (listBefore_ne yw) with h|h
    · exact p.clear h yw.2.1
    exact q.clear h yw.1
  exact triangle free (q.rev.inward p.first) q.start q.finish p.finish q.lt p.lt.ne.symm jb
    q.clear yw q.last p.last

theorem recover (free : HalfBridgeFree (Before rows) 6)
    (p : Seen rows f i j x y z) (q : Seen rows f a b x w z) :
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
          p.clear p.first h q.first
      exact triangle free q.rev q.start q.finish p.start q.lt ia p.lt.ne
        q.clear q.first h p.first
    rcases lt_or_gt_of_ne jb with h|h
    · exact four free q p (Ne.symm ia) h
    exact four free p q ia h
  subst w
  exact ⟨Classical.byContradiction fun ne => no_parallel_list_steps free (by decide) ne p.first q.first,
    rfl,Classical.byContradiction fun ne => no_parallel_list_steps free (by decide) ne p.last q.last⟩

end OnlineReachabilityPreservers.Detour.Arc
