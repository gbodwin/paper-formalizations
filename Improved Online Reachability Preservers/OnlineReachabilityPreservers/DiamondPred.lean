import OnlineReachabilityPreservers.DiamondCount

/-! All intervening starts inherit the outward extensions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p L S : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x y : Fin n}

theorem StrongStep.inward (step : StrongStep rows i x y)
    {z : Fin n} (xz : Before rows i x z) (zy : Before rows i z y) : StrongStep rows i z y := by
  refine ⟨zy,?_⟩
  intro A B u v
  obtain ⟨j,k,a,b,jk,ji,ki,hj,hk,ha,hb,ya,ab,bx⟩ := step.2 A B u v
  change Before rows i b x at bx
  exact ⟨j,k,a,b,jk,ji,ki,hj,hk,ha,hb,ya,ab,
    show Before rows i b z from ⟨bx.1,xz.2.1,lt_trans bx.2.2 xz.2.2⟩⟩

theorem interval_embedding (s : List (Fin n)) (ss : s.Nodup) {a : ℕ} (fit : a+S ≤ s.length) :
    ∃ f : Fin S ↪ Fin n, ∀ t, f t ∈ s ∧ s.idxOf (f t) = a+t.val := by
  let g (t : Fin S) := s.get ⟨a+t.val,by omega⟩
  have eq (t : Fin S) : s.idxOf (g t) = a+t.val := by
    unfold g
    exact ss.idxOf_getElem (a+t.val) (by omega)
  exact ⟨⟨g,fun x y e => Fin.ext (Nat.add_left_cancel
    ((eq x).symm.trans ((congrArg s.idxOf e).trans (eq y))))⟩,fun t => ⟨List.get_mem ..,eq t⟩⟩

theorem StrongStep.starts (step : StrongStep rows i x y) (ss : (rows i).Nodup)
    (far : (rows i).idxOf x + S ≤ (rows i).idxOf y) :
    ∃ f : Fin S ↪ Fin n, ∀ t, StrongStep rows i (f t) y := by
  obtain ⟨f,h⟩ := interval_embedding _ ss (far.trans (List.idxOf_le_length ..))
  refine ⟨f,fun t => ?_⟩
  by_cases eq : x = f t
  · exact eq ▸ step
  obtain ⟨mem,e⟩ := h t
  have ne := mt (List.idxOf_inj step.1.1).mp eq
  exact step.inward ⟨step.1.1,mem,by omega⟩ ⟨mem,step.1.2.1,by omega⟩

end OnlineReachabilityPreservers.Detour
