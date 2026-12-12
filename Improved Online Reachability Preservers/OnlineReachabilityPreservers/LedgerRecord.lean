import OnlineReachabilityPreservers.LedgerChoice

/-! A visible record determines the two comparisons, including their rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ledger
open Finset Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows : Fin p → List (Fin n)} {f : Fin p → Fin 2}
  {i j a b c : Fin p} {x y z w v : Fin n}

theorem single_view (s : Single rows i j y) : Single (view rows f) i j y :=
  ⟨s.1,fun {_} hi hj => s.2 ((part rows f i).subset hi) ((part rows f j).subset hj)⟩

def Visible (rows : Fin p → List (Fin n)) (f : Fin p → Fin 2)
    (i j c : Fin p) (x y z : Fin n) : Prop :=
  Single rows i j y ∧ Single rows j c z ∧ c ≠ i ∧
  Locked (view rows f) i x y ∧ Before (view rows f) j y z ∧ z ∈ view rows f c

theorem recover (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (left : Visible rows f i j c x y z) (right : Visible rows f a b c x w v) :
    i = a ∧ y = w ∧ j = b ∧ z = v := by
  have ok : BridgeFree (Before (view rows f)) (h+5) :=
    localOrderAdmissible_of_sublist (half := false) (k := h+5) ss (part rows f) free
  obtain ⟨ij,jc,ci,xy,yz,zc⟩ := left
  obtain ⟨ab,bc,ca,xw,wv,vc⟩ := right
  obtain ⟨rfl,rfl⟩ := Ledger.meet ok (single_view ij) (single_view ab) ij.1 ab.1 xy yz xw wv
    ci jc.1.symm ca bc.1.symm (single_view jc) zc vc
  exact ⟨parallel ok xy.1 xw.1,rfl,parallel ok yz wv,rfl⟩

theorem visible_of_seen {r : List (Fin p)}
    (lock : ∀ g : Fin p → Fin 2, g i = 1 → (∀ b ∈ r, g b = 0) → Locked (view rows g) i x y)
    (ij : Single rows i j y) (yz : Before rows j y z) (ci : c ≠ i)
    (jc : Single rows j c z) (zc : z ∈ rows c) (seen : See f {i,j,c} r.toFinset) :
    Visible rows f i j c x y z := by
  have hc := seen.1 c (by simp)
  exact ⟨ij,jc,ci,lock f (seen.1 _ (by simp)) (fun b hb => seen.2 b (List.mem_toFinset.mpr hb)),
    showStep (seen.1 _ (by simp)) yz,by simpa [view,hc] using zc⟩

end OnlineReachabilityPreservers.Detour.Ledger
