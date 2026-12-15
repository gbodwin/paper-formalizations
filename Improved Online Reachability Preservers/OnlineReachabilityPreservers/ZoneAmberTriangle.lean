import OnlineReachabilityPreservers.ZoneAmberRecover

/-! Every retained directed comparison belongs to at most one directed triangle. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
def turn (t : Corner rows) : Corner rows :=
  ⟨t.y,t.z,t.x,t.j,t.k,t.i,t.jk,t.ij.symm,t.ik.symm,t.yz,t.zx,t.xy⟩

def Complete (t : Corner rows) := Screen t ∧ Screen (turn t) ∧ Screen (turn (turn t))

theorem Complete.rotate {t : Corner rows} (h : Complete t) : Complete (turn t) :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem Selected.complete {kept : Fin p → List (Fin n)}
    (sel : Selected rows kept) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6)
    {t : Corner rows} (a : Alive kept t) : Complete t :=
  ⟨sel.screen one free a,sel.screen one free ⟨a.2.1,a.2.2,a.1⟩,
    sel.screen one free ⟨a.2.2,a.1,a.2.1⟩⟩

theorem Regular.complete (h : Regular rows) (t : Corner rows) : Complete t :=
  ⟨h t,h _,h _⟩

variable {t r : Corner rows}

theorem Screen.base (h : Screen t) : First rows t.i t.j t.x t.y t.z :=
  h _ _ ⟨Or.inl rfl,t.xy⟩ t.yz

theorem edge (ht : Complete t) (hr : Complete r) (one : Unique rows)
    (x : t.x = r.x) (y : t.y = r.y) : t = r := by
  have i := same_row one t.xy (x ▸ r.xy.1) (y ▸ r.xy.2.1)
  have h : First rows r.j r.k t.y r.z t.x := by rw [x,y]; exact hr.2.1.base
  obtain ⟨j,k,z⟩ := ht.2.1.base.unique h t.yz t.zx (show Before rows r.j t.y r.z from y ▸ r.yz) (show Before rows r.k r.z t.x from x ▸ r.zx)
  cases t
  cases r
  dsimp only [turn] at x y z i j k
  subst_vars
  rfl

end OnlineReachabilityPreservers.Amber
