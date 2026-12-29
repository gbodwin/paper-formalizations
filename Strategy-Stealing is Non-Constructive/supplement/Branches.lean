import Poison
/-! Lines 355–368. Equality of game values after splitting the openings. -/
namespace Steal.Order
variable {X : Type}

theorem branches (P : Order X) (m : X) (least : ∀ x, P.le m x = true)
    (xs : List X) (c : Covers xs) :
    let Xval := Result P (cut P full m) true
    (Move P m ↔ ¬ Xval) ∧ ((∃ x, x ≠ m ∧ Move P x) ↔ Xval) ∧
    (Result P full true ↔ (Xval ∨ ¬ Xval)) := by
  dsimp only
  have reorder (x : X) : cut P (cut P full m) x = cut P full x := by
    funext y; apply propext
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun ym => h.2 (P.trans y m x ym (least x))⟩,h.2⟩⟩
  have mn : Move P m ↔ ¬ Result P (cut P full m) true :=
    ⟨fun w => unique (show Result P (cut P full m) false from w),
      (total xs c P _).resolve_left⟩
  have others : (∃ x, x ≠ m ∧ Move P x) ↔ Result P (cut P full m) true := by
    constructor
    · rintro ⟨x,ne,w⟩
      exact .win (x:=x) ⟨trivial,fun hx => ne (P.antisymm _ _ hx (least x))⟩
        (by rw [reorder]; exact w)
    · intro h
      cases h with
      | @win _ x ok lose =>
        rw [reorder] at lose
        exact ⟨x,fun e => ok.2 (by rw [e]; exact P.refl _),lose⟩
  refine ⟨mn,others,?_⟩
  rw [← mn,← others]
  constructor
  · intro w
    cases w with
    | @win _ x _ lose =>
      by_cases eq : x = m
      · subst x; exact .inr lose
      · exact .inl ⟨x,eq,lose⟩
  · rintro (⟨x,_,w⟩|w)
    · exact .win (x:=x) trivial w
    · exact .win (x:=m) trivial w
end Steal.Order

namespace Steal.Chomp
open Order
theorem figure4 (m n : Nat) (h : 0 < m+n) :
    ∃ b : Safe m n, b.val = (0,0) ∧
      let Xval := Literal (eat full b.val) true
      (Move (bar m n) b ↔ ¬ Xval) ∧
      ((∃ x, x ≠ b ∧ Move (bar m n) x) ↔ Xval) ∧
      (Literal (m:=m) (n:=n) full true ↔ (Xval ∨ ¬ Xval)) := by
  have safe : ((0,0) : Square m n) ≠ poison m n := by
    intro e
    have a := congrArg (fun i : Square m n => i.1.val) e
    have d := congrArg (fun i : Square m n => i.2.val) e
    simp [poison] at a d
    omega
  let b : Safe m n := ⟨(0,0),safe⟩
  refine ⟨b,rfl,?_⟩
  have value (A : Hand (Square m n)) (v : A (poison m n)) :
      Literal A true ↔ Result (bar m n) (restrict A) true :=
    ⟨erasePoison,fun g => restorePoison g A v rfl⟩
  obtain ⟨xs,c⟩ := coverBar m n
  have q := branches (bar m n) b (by simp [bar,b]) xs c
  have a := value (eat full b.val) (poison_stays trivial _ safe)
  rw [restrict_cut] at a
  dsimp only
  rw [a,value full trivial]
  exact q
end Steal.Chomp
