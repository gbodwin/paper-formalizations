import Results
namespace Steal
open Tile
variable {X : Type} {R B : Goal X}

theorem redCellReply (xs : List X) (c : Covers xs) (u : Up R) (v : Up B) (d : Dual R B)
    (red : Force R B true nil nil) (k : Bool) (x : X) :
    Reply (pair R B) (cell k x) r := by
  refine ⟨by simp,by simp [pair,put,nil],?_⟩
  have sep : Sep (put (nil : Board X) (cell k x)) (put nil r) := by simp [Sep,put,nil]
  apply (determined _ (listTiles xs c) (pairUp u v) (pairUp u v) (lemma23 d) sep).resolve_left
  intro g
  cases g with
  | done w _ => simp [pair,put,nil] at w
  | @play _ _ i clear f next =>
    by_cases ib : i = b
    · subst i
      have eq : put (put (nil : Board X) (cell k x)) b = put (put nil b) (cell k x) := by
        funext j; simp [put,nil,or_comm]
      rw [eq] at next
      exact redBlock v d red (.play clear (by simp [Free,put,nil]) next)
    · have ir : i ≠ r := fun e => f.2 (.inl e)
      cases next with
      | done a _ => simp [pair,put,nil,Ne.symm ir,Ne.symm ib] at a
      | wait _ _ h =>
        exact (h b (by simp [Free,put,nil,Ne.symm ib])).clear (.inl ⟨.inr (.inl rfl),.inl rfl⟩)

theorem redUnique (xs : List X) (c : Covers xs) (u : Up R) (v : Up B) (d : Dual R B)
    (red : Force R B true nil nil) (x : Tile X) : Winning (pair R B) x ↔ x = r := by
  have only (y : Tile X) (w : Winning (pair R B) y) : y = r := by
    cases y with
    | r => rfl
    | b => exact False.elim (lemma25 v d red w)
    | cell k a =>
      obtain ⟨_,no,h⟩ := redCellReply xs c u v d red k a
      cases w with
      | done z _ => contradiction
      | wait _ _ next => exact False.elim (incompatible (next r (by simp [Free,put,nil])) h)
  obtain ⟨y,w⟩ := pairFirst xs c u v d
  exact ⟨only x,fun e => (e.trans (only y w).symm).symm ▸ w⟩

namespace Hex
theorem uniqueToken (hex : HexTheorem) {n : Nat} (pos : 0 < n) (Q : Board n)
    (x : Tile (Blank Q)) :
    Best (build Q).wins x ↔
      (decision Q ∧ x = r) ∨ (¬ decision Q ∧ x = b) := by
  rw [best_iff (theorem15 Q hex pos).2.2.2.2.1,implements]
  have d := winDual hex Q pos
  have c := allBlanks Q
  have u := winUp Q true
  have v := winUp Q false
  by_cases red : decision Q
  · rw [redUnique _ c u v d red]
    simp [red]
  · have blue := (determined _ c u v d (fun _ h => False.elim h)).resolve_left red
    rw [lemma24 _ c u v d blue]
    simp [red]
end Hex
end Steal
