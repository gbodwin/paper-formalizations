import OnlineReachabilityPreservers.TurnPacking

/-! Reduce a packing bound to the short-cycle certificate. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p t : ℕ}

theorem turn_core (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (none : ∀ C, ¬ SixTurns rows t C) :
    ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ (2*(4*(2*(t+1)))^2)*(∑ i, (kept i).length) ∧
      HalfBridgeFree (Before kept) 6 ∧ NoCycle kept 2 := by
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) := (sub i).nodup (ss i)
  have half := removeOppositeIntersections_mass ss free (by decide)
  obtain ⟨kept,inside,mass,turn⟩ := turn_cut base nd t
  have part (i) := (inside i).trans (sub i)
  refine ⟨kept,part,half.trans ((Nat.mul_le_mul_left 2 mass).trans_eq (mul_assoc ..).symm),
    localOrderAdmissible_of_sublist (half := true) (k := 6) (paths := rows)
      (kept := kept) ss part free,?_⟩
  have lift {i x y} (s : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (ss i) (part i) s
  intro i x y a xy back simple off short
  cases back with
  | nil => exact listBefore_ne xy rfl
  | @cons j _ z _ b yz trail =>
    have ij : i ≠ j := fun h => off (List.mem_cons.mpr (.inl h))
    cases trail with
    | nil =>
      exact listBefore_ne xy (removeOppositeIntersections_unique ss free (by decide) ij
        ((inside i).subset xy.1) ((inside j).subset yz.2.1)
        ((inside i).subset xy.2.1) ((inside j).subset yz.1))
    | @cons k _ u _ c zu rest =>
      have empty : c = [] := by simp at short; exact short
      subst c
      cases rest
      have ik : i ≠ k := fun h => off (by simp [h])
      have jk : j ≠ k := by simpa using simple
      exact none _ ⟨i,j,k,x,y,z,ij,ik,jk,lift xy,lift yz,lift zu,
        (turn ij ik jk xy yz zu).lift ss sub,(turn jk ij.symm ik.symm yz zu xy).lift ss sub,
        (turn ik.symm jk.symm ij zu xy yz).lift ss sub,rfl⟩

end OnlineReachabilityPreservers.Detour
