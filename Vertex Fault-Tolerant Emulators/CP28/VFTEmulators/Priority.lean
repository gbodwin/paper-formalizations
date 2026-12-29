import VFTEmulators.MinTie

namespace VFTEmulators.Online.Priority
open Finset Node Job _root_.VFTEmulators.Online.Min
open scoped ENNReal
noncomputable section
variable {m d : ℕ} {i : Fin m} {r : Job m} {c : Tape m d} {F : Finset (Node m)}

/-- A single ordering of all vertices. Smaller ranks have priority. -/
abbrev Order (m : ℕ) := Node m ≃ Fin (Fintype.card (Node m))

scoped instance finiteOrder (m : ℕ) : Fintype (Order m) :=
  Fintype.ofInjective (fun p : Order m => p.toFun) (by
    intro p q h; apply Equiv.ext; intro x; exact congrFun h x)

def before (π : Order m) := π b < π t

/-- The predicted minimum-cardinality witness, with no tape input. -/
def pick (π : Order m) (r : Job m) : Finset (Node m) :=
  match r with
  | twig i => if i.val = 0 ∧ π u < π a then {u} else {a}
  | test => if π b < π t then {b} else {t}
  | _ => prefer r

def ledger (π : Order m) (c : Tape m d) : Schedule.Trace (Job m) (Node m) := ⟨take c,pick π⟩

/-- Minimum size, with ties decided by the lowest-ranked vertex in
the symmetric difference. This is lexicographic order on sorted lists. -/
def wins (π : Order m) (P F : Finset (Node m)) : Prop :=
  P.card ≤ F.card ∧ (P.card = F.card → P = F ∨
    ∃ x ∈ P \ F, ∀ y ∈ F \ P, π x < π y)

theorem same_wins (π : Order m) (P : Finset (Node m)) : wins π P P :=
  ⟨le_rfl,fun _ => .inl rfl⟩

theorem single (π : Order m) (x : Node m) (pos : F.Nonempty)
    (first : ∀ y, F = {y} → x = y ∨ π x < π y) : wins π {x} F := by
  refine ⟨by simpa using card_pos.mpr pos,fun eq => ?_⟩
  obtain ⟨y,rfl⟩ := card_eq_one.mp (eq.symm.trans (card_singleton x))
  rcases first y rfl with rfl|lt
  · exact .inl rfl
  have ne : x ≠ y := fun h => lt.ne (congrArg π h)
  exact .inr ⟨x,by simp [ne],fun w hz => by
    have h := mem_singleton.mp (mem_sdiff.mp hz).1
    rwa [h]⟩

theorem twig_options {y : Node m} (bad : demand c (twig i) {y}) :
    a = y ∨ (u = y ∧ i.val = 0) := by
  by_cases ha : a = y
  · exact .inl ha
  have free : a ∉ ({y} : Finset _) := by simp [ha]
  have hu : u = y := by
    by_contra h
    have ok : u ∉ ({y} : Finset _) := by simp [h]
    exact three_step (x := a) (y := u) bad
      (Min.step c (twig i) _ (root i) trivial (by simp [time]) bad.2.1 free).1
      (Min.step c (twig i) _ anchor trivial (by simp [time]; omega) ok free).2
      (Min.step c (twig i) _ trunk trivial (by simp [time]; omega) bad.2.2.1 ok).2
  refine .inr ⟨hu,?_⟩
  by_contra nz
  let j : Fin m := ⟨0,by omega⟩
  have hj : leaf j ∉ ({y} : Finset _) := by simp [← hu]
  exact three_step (x := a) (y := leaf j) bad
    (Min.step c (twig i) _ (root i) trivial (by simp [time]) bad.2.1 free).1
    (Min.step c (twig i) _ (root j) trivial (by simp [time,j]) hj free).2
    (Min.step c (twig i) _ (twig j) trivial (by simp [time,j]; omega) hj bad.2.2.1).1

theorem ranked (π : Order m) (bad : demand c r F) : wins π (pick π r) F := by
  by_cases empty : pick π r = ∅
  · rw [empty]
    refine ⟨by simp,fun h => .inl (card_eq_zero.mp h.symm).symm⟩
  cases r <;> try (simp [pick,prefer] at empty)
  · apply single π a ⟨_,brace_req bad⟩
    intro y eq
    subst F
    exact .inl (mem_singleton.mp (brace_req bad))
  · rename_i i
    simp only [pick]
    split
    · rename_i h
      apply single π u (twig_req bad)
      intro y eq
      subst F
      rcases twig_options bad with rfl|⟨rfl,_⟩
      · exact .inr h.2
      exact .inl rfl
    · rename_i h
      apply single π a (twig_req bad)
      intro y eq
      subst F
      rcases twig_options bad with rfl|⟨rfl,z0⟩
      · exact .inl rfl
      exact .inr (lt_of_le_of_ne (le_of_not_gt (fun l => h ⟨z0,l⟩))
        (π.injective.ne (by simp)))
  · rw [spoke_req bad]
    exact same_wins π _
  · have ht := test_req bad
    have pos : F.Nonempty := by rcases ht with h|h <;> exact ⟨_,h⟩
    simp only [pick]
    split
    · rename_i lt
      apply single π b pos
      intro y eq
      subst F
      simp only [mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact .inl rfl
      exact .inr lt
    · rename_i le
      apply single π t pos
      intro y eq
      subst F
      simp only [mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact .inr (lt_of_le_of_ne (le_of_not_gt le) (π.injective.ne (by simp)))
      exact .inl rfl

end
end VFTEmulators.Online.Priority
