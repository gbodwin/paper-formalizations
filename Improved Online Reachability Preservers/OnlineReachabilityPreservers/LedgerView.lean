import OnlineReachabilityPreservers.LedgerMeet
import OnlineReachabilityPreservers.LedgerMask

/-! Coloring is only used for counting. No row is removed from the final
family merely because it witnesses a short return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ledger
open Finset Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p h S : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x y : Fin n}
  {a : List (Fin p)} {f : Fin p → Fin 2}

def view (rows : Fin p → List (Fin n)) (f : Fin p → Fin 2) (i : Fin p) :=
  if f i = 1 then rows i else []

theorem part (rows : Fin p → List (Fin n)) (f : Fin p → Fin 2) (i) :
    (view rows f i).Sublist (rows i) := by unfold view; split <;> simp

theorem showStep (on : f i = 1) (step : Before rows i x y) : Before (view rows f) i x y := by
  simpa only [SourceAudit.BeforeIn,view,on,↓reduceIte] using step

theorem showLock (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (step : Before rows i x y) (ret : Route rows y x a) (nd : a.Nodup) (off : i ∉ a)
    (short : a.length ≤ h) (on : f i = 1) (dead : ∀ j ∈ a, f j = 0) :
    Locked (view rows f) i x y := by
  refine ⟨showStep on step,?_⟩
  intro u b v t start ib yv tail clean oi ob small
  have live {j z} (hz : z ∈ view rows f j) : j ∉ a := by
    intro m
    simp [view,dead j m] at hz
  have extra : ∃ l, Route rows y u l ∧ l.Nodup ∧ l.length ≤ h+1 ∧
      ∀ j ∈ l, j=i ∨ j ∈ a := by
    rcases start with rfl|xu
    · exact ⟨_,ret,nd,by omega,fun j m => .inr m⟩
    have step' := listBefore_of_sublist (ss i) (part rows f i) xu
    refine ⟨_,ret.append (.single step'),List.nodup_append_comm.mpr
      (List.nodup_cons.mpr ⟨off,nd⟩),by simp [short],?_⟩
    intro j m
    simpa [or_comm] using m
  obtain ⟨l,r,s,len,sub⟩ := extra
  apply (r.append (tail.lift ss (part rows f))).forbidden _ _
    (listBefore_of_sublist (ss b) (part rows f b) yv) (by rw [List.length_append]; omega) free
  · refine List.nodup_append.mpr ⟨s,clean,?_⟩
    rintro j left _ right rfl
    obtain ⟨z,hz⟩ := tail.active right
    exact (sub j left).elim (fun eq => oi (eq ▸ right)) (live hz)
  intro m
  exact (sub b ((List.mem_append.mp m).resolve_right ob)).elim ib.symm (live yv.1)

theorem starts (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (step : Before rows i x y) (ret : Route rows y x a) (nd : a.Nodup) (off : i ∉ a)
    (short : a.length ≤ h) (far : (rows i).idxOf x + S ≤ (rows i).idxOf y) :
    ∃ g : Fin S ↪ Fin n, ∀ k (f : Fin p → Fin 2), f i = 1 → (∀ j ∈ a, f j = 0) →
      Locked (view rows f) i (g k) y := by
  obtain ⟨g,b⟩ := interval_embedding _ (ss i) (far.trans (List.idxOf_le_length ..))
  refine ⟨g,fun k f on dead => ?_⟩
  have lock := showLock ss free step ret nd off short on dead
  by_cases eq : x = g k
  · exact eq ▸ lock
  obtain ⟨mem,e⟩ := b k
  have ne := mt (List.idxOf_inj step.1).mp eq
  exact lock.inward (showStep on ⟨step.1,mem,by omega⟩) (showStep on ⟨mem,step.2.1,by omega⟩)

end OnlineReachabilityPreservers.Detour.Ledger
