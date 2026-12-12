import OnlineReachabilityPreservers.InteriorRoute

/-! Each entry records a return, a later row, and a clear predecessor
at the landing of that later row. Work on the original lists throughout. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [LinearOrder I] [DecidableEq V] {rows : I → List V}
  {i j a b c : I} {x y w z v : V} {l s : List I} {h : ℕ}

structure Entry (rows : I → List V) (h : ℕ) (i j c : I) (x y z : V) (l : List I) : Prop where
  first : Before rows i x y
  last : Before rows j y z
  later : i < j
  clear : Arc.Clear rows i j y
  ret : Route rows y x l
  nd : l.Nodup
  len : l.length ≤ h
  early : ∀ r ∈ l, r < i
  safe : ∀ u, Before rows j y u → ∀ r ∈ l, u ∉ rows r
  prev : c < j
  on : z ∈ rows c
  absent : y ∉ rows c
  outside : Arc.Clear rows c j z

theorem Entry.third (p : Entry rows h i j c x y z l) : c ≠ i := by
  rintro rfl
  exact p.absent p.first.2.1

theorem Entry.off (p : Entry rows h i j c x y z l) : c ∉ l :=
  fun m => p.safe _ p.last _ m p.on

theorem Entry.out (p : Entry rows h i j c x y z l)
    (free : HalfBridgeFree (Before rows) 6) : x ∉ rows j := by
  intro on
  rcases listBefore_total (paths := rows) (i := j) on p.last.1 (listBefore_ne p.first) with xy|yx
  · exact no_parallel_list_steps free (by decide) p.later.ne p.first xy
  exact p.clear yx p.first.1

theorem Entry.cross (p : Entry rows h i j c x y z l)
    (q : Entry rows h a b c x w v s) (free : HalfBridgeFree (Before rows) 6) : i ≠ b :=
  fun eq => q.out free (eq ▸ p.first.1)

theorem Entry.begin_first (p : Entry rows h i j c x y z l)
    (q : Entry rows h a b c x w v (i::s)) (free : HalfBridgeFree (Before rows) 6) :
    Before rows i w y := by
  have ia : i < a := q.early _ (by simp)
  have mw : w ∈ rows i := by cases q.ret with | cons step => exact step.1
  rcases listBefore_total (paths := rows) mw p.first.1 (listBefore_ne q.first).symm with wx|xw
  · exact trans wx p.first
  exact (no_parallel_list_steps free (by decide) ia.ne xw q.first).elim

theorem Entry.begin_second (p : Entry rows h i j c x y z l)
    (q : Entry rows h a b c x w v (j::s)) (free : HalfBridgeFree (Before rows) 6) :
    Before rows j w z := by
  have ja : j < a := q.early _ (by simp)
  have ia := p.later.trans ja
  have mw : w ∈ rows j := by cases q.ret with | cons step => exact step.1
  have diff : w ≠ y := by
    rintro rfl
    exact no_parallel_list_steps free (by decide) ia.ne p.first q.first
  rcases listBefore_total (paths := rows) mw p.last.1 diff with wy|yw
  · exact trans wy p.last
  exact (free (by decide) (threeListBridge p.later.ne ia.ne.symm ja.ne.symm p.first yw q.first) ja).elim

end OnlineReachabilityPreservers.Detour.Interior
