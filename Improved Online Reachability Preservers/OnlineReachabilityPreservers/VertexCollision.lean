import OnlineReachabilityPreservers.VertexTrace

/-! Every dangerous terminal collision gives a return to a copied
vertex, and its first position after departure must still be present. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.VertexTrace
open Detour DescendingReturn Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h : ℕ} {rows kept : Fin p → List (Fin n)} {S : Finset (Fin n)}

def Quiet (rows kept : Fin p → List (Fin n)) (h : ℕ) (S : Finset (Fin n)) :=
  ∀ i x y, x ∈ S → y ∈ kept i → ¬ Loop rows h i x y

theorem Quiet.safe {V : Type*} [DecidableEq V] {copies : Fin p → List V}
    (quiet : Quiet rows kept h S) (project : V → Fin n)
    (here : ∀ ⦃i x y⦄, Before copies i x y →
      Before rows i (project x) (project y) ∧ project y ∈ kept i)
    (rare : ∀ ⦃i j x y⦄, x ∈ copies i → y ∈ copies j → project x = project y → x ≠ y → project x ∈ S) :
    Safe copies project (h+1) := by
  intro d v a inj size steps same
  by_contra diff
  cases d with
  | zero => exact diff rfl
  | succ d =>
    have start := rare (steps 0).1 (steps (Fin.last d)).2.1 same diff
    have first := here (steps 0)
    have path := Route.of_fin (project ∘ fun j : Fin (d+1) => v j.succ)
      (fun j => a j.succ) (fun j => (here (steps j.succ)).1)
    change Route rows (project (v (0 : Fin (d+1)).succ))
      (project (v (Fin.last (d+1)))) _ at path
    rw [← same] at path
    have nd := List.nodup_ofFn.mpr inj
    rw [List.ofFn_succ] at nd
    obtain ⟨off,ok⟩ := List.nodup_cons.mp nd
    exact quiet (a 0) _ _ start first.2
      ⟨first.1,_,path,ok,off,by rw [List.length_ofFn]; omega⟩

end OnlineReachabilityPreservers.VertexTrace
