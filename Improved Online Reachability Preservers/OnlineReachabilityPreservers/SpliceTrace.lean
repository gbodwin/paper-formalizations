import OnlineReachabilityPreservers.BeaconFrozen

/-! A shortcut keeps witnesses for the two pieces containing its endpoints. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
local notation "Before" => SourceAudit.BeforeIn
variable {I J V : Type*} [DecidableEq V] {rows : I → List V}
  {pieces : J → List V} {parent : J → I} {a b : List I} {c : List J}
  {x y z : V} {r : I}

def On (pieces : J → List V) (parent : J → I) (c : List J) (r : I) (x : V) :=
  ∃ i ∈ c, parent i = r ∧ x ∈ pieces i

inductive Trace (rows : I → List V) (pieces : J → List V) (parent : J → I) (c : List J) :
    V → V → List I → Prop
  | nil (x : V) : Trace rows pieces parent c x x []
  | cons {x y z : V} {r : I} {a : List I} : Before rows r x y → On pieces parent c r x → On pieces parent c r y →
      Trace rows pieces parent c y z a → Trace rows pieces parent c x z (r::a)

theorem Trace.route (t : Trace rows pieces parent c x y a) : Route rows x y a := by
  induction t with
  | nil => exact .nil _
  | cons step _ _ _ ih => exact .cons step ih

theorem Trace.more (t : Trace rows pieces parent c x y a) (i : J) :
    Trace rows pieces parent (i::c) x y a := by
  have add {u v} (h : On pieces parent c u v) : On pieces parent (i::c) u v := by
    obtain ⟨j,m,eq,on⟩ := h
    exact ⟨j,List.mem_cons_of_mem _ m,eq,on⟩
  induction t with
  | nil => exact .nil _
  | cons step l w _ ih => exact .cons step (add l) (add w) ih

theorem Trace.cut (t : Trace rows pieces parent c x z (a ++ r::b)) :
    ∃ u v, Route rows x u a ∧ On pieces parent c r u ∧ Before rows r u v ∧
      On pieces parent c r v ∧ Trace rows pieces parent c v z b := by
  induction a generalizing x with
  | nil =>
    cases t with
    | cons step l w rest => exact ⟨_,_,.nil _,l,step,w,rest⟩
  | cons i a ih =>
    cases t with
    | cons step _ _ rest =>
      obtain ⟨u,v,pre,more⟩ := ih rest
      exact ⟨u,v,.cons step pre,more⟩

end OnlineReachabilityPreservers.Detour.Splice
