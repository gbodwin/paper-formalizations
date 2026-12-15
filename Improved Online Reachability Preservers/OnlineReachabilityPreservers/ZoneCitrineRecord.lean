import OnlineReachabilityPreservers.ZoneCitrineShortcut

/-! Records for a long return. The continuation and the terminal row are absent from the returning family. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Ledger
variable {a c : Fin p} {u v : Fin n}

structure Record (rows core : Fin p → List (Fin n)) (h : ℕ)
    (i j c : Fin p) (u y z : Fin n) : Prop where
  active : y ∈ core i
  start : Before rows i u y
  last : Before rows j y z
  joint : Single rows i j y
  final : Single rows j c z
  landing : z ∈ rows c
  idle : core j = []
  quiet : core c = []
  back : ∃ x l, Route core y x l ∧ l.Nodup ∧ i ∉ l ∧ l.length ≤ h ∧
    (x = u ∨ Before rows i x u)

theorem Record.same (free : BridgeFree (Before rows) (h+5))
    (r : Record rows core h i j c u y z) (q : Record rows core h a j c u w v) :
    i = a ∧ y = w ∧ z = v := by
  have mid : y = w := by
    by_contra ne
    have ia : i ≠ a := by
      rintro rfl
      exact ne (r.joint.2 q.start.2.1 q.last.1).symm
    rcases listBefore_total (paths := rows) r.last.1 q.last.1 ne with lt|lt
    · exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge r.joint.1 ia.symm
        q.joint.1 r.start lt q.start)
    exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge q.joint.1 ia
      r.joint.1 q.start lt r.start)
  subst w
  exact ⟨parallel free r.start q.start,rfl,(r.final.2 q.last.2.1 q.landing).symm⟩

theorem Record.reach (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (core i).Sublist (rows i))
    (free : BridgeFree (Before rows) (h+5))
    (r : Record rows core h i j c u y z) (q : Record rows core h a b c u w v) :
    ∃ s, Route rows w y s ∧ s.Nodup ∧ s.length ≤ h+2 ∧ ∀ d ∈ s, core d ≠ [] := by
  obtain ⟨x,l,route,nd,off,len,step⟩ := q.back
  obtain ⟨s,path,one,small,inside⟩ :=
    shorten free (route.lift ss sub) nd off len step q.start r.start
  refine ⟨s,path,one,small,?_⟩
  intro d m
  rcases inside d m with rfl|rfl|on
  · exact List.ne_nil_of_mem q.active
  · exact List.ne_nil_of_mem r.active
  obtain ⟨t,present⟩ := route.active on
  exact List.ne_nil_of_mem present

end OnlineReachabilityPreservers.Detour.Citrine
