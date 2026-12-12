import OnlineReachabilityPreservers.LedgerRecord

/-! A record with largest endpoint rank needs to hide only its own
return. At a fixed key no two different records have the same second row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Summit
open Finset Ledger Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows : Fin p → List (Fin n)}
  {i j a b c : Fin p} {x y z w v : Fin n} {B C : Finset (Fin p)}

structure Entry (rows : Fin p → List (Fin n)) (i j c : Fin p) (x y z : Fin n)
    (B : Finset (Fin p)) : Prop where
  first : Before rows i x y
  last : Before rows j y z
  joint : Single rows i j y
  final : Single rows j c z
  other : c ≠ i
  on : z ∈ rows c
  off : i ∉ B ∧ j ∉ B ∧ c ∉ B
  locked : ∀ f : Fin p → Fin 2, f i = 1 → (∀ r ∈ B, f r = 0) → Locked (view rows f) i x y

theorem Entry.same (free : BridgeFree (Before rows) (h+5))
    (left : Entry rows i j c x y z B) (right : Entry rows a j c x w v C) :
    i = a ∧ y = w ∧ z = v := by
  have middle : y = w := by
    by_contra ne
    have ia : i ≠ a := by
      rintro rfl
      exact ne (left.joint.2 right.first.2.1 right.last.1).symm
    rcases listBefore_total (paths := rows) left.last.1 right.last.1 ne with lt|lt
    · exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge left.joint.1 ia.symm
        right.joint.1 left.first lt right.first)
    exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge right.joint.1 ia
      left.joint.1 right.first lt left.first)
  subst w
  exact ⟨parallel free left.first right.first,rfl,(left.final.2 right.last.2.1 right.on).symm⟩

theorem Entry.ordered (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (left : Entry rows i j c x y z B) (right : Entry rows a b c x w v C)
    (order : (rows c).idxOf z ≤ (rows c).idxOf v) (first : i ∉ C) (last : j ∉ C) :
    j = b := by
  let f : Fin p → Fin 2 := fun q => if q ∈ C then 0 else 1
  have ok : BridgeFree (Before (view rows f)) (h+5) :=
    localOrderAdmissible_of_sublist (half := false) (k := h+5) ss (part rows f) free
  have hit {q} (m : q ∉ C) : f q = 1 := by simp [f,m]
  have lock := right.locked f (hit right.off.1) (fun q m => by simp [f,m])
  have walk (e : List (Fin p)) := meet_ordered (e := e) ok (single_view left.joint) (single_view right.joint)
    left.joint.1 right.joint.1 (showStep (hit first) left.first) (showStep (hit last) left.last)
    lock (showStep (hit right.off.2.1) right.last)
  rcases order.eq_or_lt with eq|lt
  · have same := (List.idxOf_inj left.on).mp eq
    subst v
    exact walk [] (.nil _) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact walk [c] (.single (showStep (hit right.off.2.2) ⟨left.on,right.on,lt⟩)) (by simp) (by simp)
    (by simpa using left.other.symm) (by simpa using left.final.1)
    (by simpa using right.other.symm) (by simpa using right.final.1)

end OnlineReachabilityPreservers.Detour.Summit
