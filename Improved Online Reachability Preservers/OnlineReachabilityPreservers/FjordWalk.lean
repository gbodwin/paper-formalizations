import OnlineReachabilityPreservers.FjordBypass

/-! Two returns extending past opposite ends of the comparison
rule out even a competing walk of seven steps with repeated labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fjord
open River
local notation "Before" => SourceAudit.BeforeIn
variable {V I : Type*} [DecidableEq V] {rows : I → List V}

theorem protected_step (meet : LinearMeet rows) (safe : NoDirectedComparisonTriangle rows)
    (free : BridgeFree (Before rows) 8)
    {R : I} {s t y z : V} {B C D E F G : I} (st : Before rows R s t)
    (out : EightReturn rows R t y B C D) (ys : Before rows R y s)
    (arr : EightReturn rows R z s E F G) (tz : Before rows R t z)
    {l : ℕ} (short : l ≤ 7) (w : OtherRowWalk rows R s t l) : False := by
  have seven : BridgeFree (Before rows) 7 := fun _ h => free (by omega)
  have lower {q} (v : OtherRowWalk rows R s t q) : 7 ≤ q := by
    by_contra! bad
    exact (safe.noWalkSeven (@meet) seven (by omega) st).false v
  have size : l = 7 := le_antisymm short (lower w)
  subst l
  obtain ⟨a,b,lt,hi,eq⟩ :=
    shortest_otherRowWalk_exists_repeat w (fun p => lower p) free st (by decide)
  have gap := triangle_free_repeat_gap (@meet) safe w (fun p => lower p) lt hi eq
  have ends := shortest_otherRowWalk_repeat_extensions w (fun p => lower p) (@meet) free
    (by decide) st lt hi eq
  have pos : b = a+4 := by omega
  subst b
  exact incompatible (@meet) safe seven w (fun q => lower q) (by omega) eq st out ys arr tz

end OnlineReachabilityPreservers.Fjord
