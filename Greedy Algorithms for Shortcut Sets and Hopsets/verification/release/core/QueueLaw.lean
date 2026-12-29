import GreedyShortcuts.PathOutputLinear

namespace ShortcutRAM.Queue
open GreedyShortcuts PathOutput PathFour PathBlocks
abbrev Pair := ℕ × ℕ

/-- Pending intervals, with their left endpoint and length. -/
structure Schedule where
  active : Pair → Bool
  children : Pair → List Pair
  charge : Pair → ℕ
  localEdge : Pair → Pair → Prop

def Schedule.keep (S : Schedule) (x : Pair) := if S.active x then [x] else []

def Schedule.run (S : Schedule) : ℕ → List Pair → Pair → Prop
  | 0,_,_ => False
  | _+1,[],_ => False
  | i+1,x::xs,e => S.localEdge x e ∨ S.run i (xs ++ (S.children x).filter S.active) e

def bill (S : Schedule) (xs : List Pair) := (xs.map S.charge).sum

theorem filter_le (S : Schedule) (xs : List Pair) :
    bill S (xs.filter S.active) ≤ bill S xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    unfold bill at *
    simp only [List.filter_cons]
    split <;> simp only [List.map_cons,List.sum_cons] <;> omega

structure Law (S : Schedule) (Valid : Pair → Prop) (goal : Pair → Prop) (e : Pair) : Prop where
  off : ∀ x, Valid x → S.active x = false → ¬goal x
  down : ∀ x, Valid x → S.active x = true → ∀ y ∈ S.children x, Valid y
  cost : ∀ x, Valid x → S.active x = true → bill S (S.children x) < S.charge x
  step : ∀ x, Valid x → S.active x = true →
    (goal x ↔ S.localEdge x e ∨ ∃ y ∈ S.children x, goal y)

variable {S : Schedule} {V G : Pair → Prop} {e : Pair}
theorem Law.execute (h : Law S V G e) (fuel : ℕ) (xs : List Pair)
    (ok : ∀ x ∈ xs, V x ∧ S.active x = true)
    (enough : bill S xs ≤ fuel) : S.run fuel xs e ↔ ∃ x ∈ xs, G x := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [Schedule.run]
    | cons x xs =>
      obtain ⟨v,a⟩ := ok x (by simp)
      have := h.cost x v a
      simp only [bill,List.map_cons,List.sum_cons] at enough
      omega
  | succ fuel ih =>
    cases xs with
    | nil => simp [Schedule.run]
    | cons x xs =>
      obtain ⟨v,a⟩ := ok x (by simp)
      have val := h.down x v a
      have ch : (∃ y ∈ (S.children x).filter S.active, G y) ↔ ∃ y ∈ S.children x, G y := by
        constructor
        · rintro ⟨y,h1,h2⟩
          exact ⟨y,(List.mem_filter.mp h1).1,h2⟩
        · rintro ⟨y,h1,h2⟩
          have hy : S.active y = true := by
            cases ha : S.active y
            · exact (h.off y (val y h1) ha h2).elim
            · rfl
          exact ⟨y,List.mem_filter.mpr ⟨h1,hy⟩,h2⟩
      rw [Schedule.run,ih]
      · simp only [List.mem_append,List.mem_cons,or_and_right,exists_or,exists_eq_left,ch,
          h.step x v a]
        rw [or_assoc]; exact or_congr Iff.rfl or_comm
      · intro y hy
        rcases List.mem_append.mp hy with hy|hy
        · exact ok _ (List.mem_cons_of_mem _ hy)
        have p := List.mem_filter.mp hy
        exact ⟨val _ p.1,p.2⟩
      · have low := filter_le S (S.children x)
        have hi := h.cost x v a
        simp only [bill,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *
        omega

theorem Law.root (h : Law S V G e) (x : Pair) (v : V x) (fuel : ℕ) (high : S.charge x ≤ fuel) :
    S.run fuel (S.keep x) e ↔ G x := by
  unfold Schedule.keep
  split
  · rename_i a
    rw [h.execute fuel _ (by simpa using And.intro v a) (by simpa [bill] using high)]
    simp
  · rename_i a
    rw [h.execute fuel _ (by simp) (by simp [bill])]
    simp [h.off x v (by simpa using a)]
end ShortcutRAM.Queue
