import OnlineReachabilityPreservers.ZoneAmberFirst

/-! A single sampling cut protects entire intervals against all original competitors. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Amber
open Finset HalfCrossing Yew Zinnia
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}
variable {kept : Fin p → List (Fin n)}

def Alive (kept : Fin p → List (Fin n)) (t : Corner rows) :=
  t.y ∈ kept t.i ∧ t.z ∈ kept t.j ∧ t.x ∈ kept t.k

def Selected (rows kept : Fin p → List (Fin n)) :=
  ∀ r : Corner rows, r.y ∈ kept r.i → r.x ∈ kept r.k →
    ∀ b, kept b ≠ [] → Protect r b

theorem select_subrows {base : Fin p → List (Fin n)} (rows : Fin p → List (Fin n)) (ss : ∀ i, (base i).Nodup) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (base i)) ∧
      (∑ i, (base i).length) ≤ 12 * ∑ i, (kept i).length ∧ Selected rows kept := by
  choose bad off size fit using keys rows
  obtain ⟨kept,sub,share,cut⟩ := Detour.cut_incidence (rows := base) Prod.fst ss
    (by decide : 0 < 3) bad off size
  refine ⟨kept,sub,share,?_⟩
  intro r y x b live
  obtain ⟨v,vb⟩ := List.exists_mem_of_ne_nil _ live
  exact fit (r.i,r.y) r ⟨rfl,rfl⟩ (cut r.i r.y y _ _ x) b (cut r.i r.y y _ _ vb)

def Screen (r : Corner rows) :=
  ∀ u v, Step r u → Before rows r.j r.y v → First rows r.i r.j u r.y v

theorem Selected.screen (sel : Selected rows kept) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6)
    {r : Corner rows} (on : Alive kept r) : Screen r := by
  intro u v s e
  have live : kept r.j ≠ [] := List.ne_nil_of_mem on.2.1
  exact (sel r on.1 on.2.2 r.j live).first s r.ij e one free

end OnlineReachabilityPreservers.Amber
