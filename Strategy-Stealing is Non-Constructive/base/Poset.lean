import Game
namespace Steal.Order
variable {X : Type}
structure Order (X : Type) where
  le : X → X → Bool
  refl : ∀ x, le x x = true
  trans : ∀ x y z, le x y = true → le y z = true → le x z = true
  antisymm : ∀ x y, le x y = true → le y x = true → x = y

def full : Hand X := fun _ => True
def cut (P : Order X) (A : Hand X) (x : X) : Hand X :=
  fun y => A y ∧ P.le y x ≠ true

inductive Result (P : Order X) : Hand X → Bool → Prop
| win {A : Hand X} {x : X} : A x → Result P (cut P A x) false → Result P A true
| lose {A : Hand X} : (∀ x, A x → Result P (cut P A x) true) → Result P A false

variable {P : Order X} {A : Hand X} {t : Bool}
theorem unique (h : Result P A t) : ¬ Result P A (!t) := by
  induction h with
  | @win A x a _ ih =>
    intro l
    cases l with | lose f => exact ih (f x a)
  | lose _ ih =>
    intro l
    cases l with | win a w => exact ih _ a w

theorem total (xs : List X) (c : Covers xs) (P : Order X) (A : Hand X) :
    Result P A true ∨ Result P A false := by
  classical
  suffices ∀ n (ys : List X), ys.length ≤ n → ∀ C, (∀ i, C i → i ∈ ys) →
      Result P C true ∨ Result P C false from
    this _ xs (Nat.le_refl _) _ (fun i _ => c i)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys le C inc
    apply Classical.or_iff_not_imp_left.mpr
    intro notWin
    refine .lose (fun i ci => ?_)
    have lt := Nat.lt_of_lt_of_le (shorter ys (inc i ci)) le
    refine (ih _ lt _ (Nat.le_refl _) (cut P C i) ?_).resolve_right
      (fun l => notWin (.win ci l))
    intro j hj
    apply (List.mem_erase_of_ne _).mpr (inc j hj.1)
    rintro rfl
    exact hj.2 (P.refl _)

def Move (P : Order X) (x : X) := Result P (cut P full x) false

theorem minimumWins (xs : List X) (c : Covers xs) (P : Order X) (m : X)
    (min : ∀ y, P.le m y = true) : ∃ x, Move P x := by
  rcases total xs c P (cut P full m) with w|l
  · cases w with
    | @win _ x _ lose =>
      have eq : cut P (cut P full m) x = cut P full x := by
        funext y
        apply propext
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
          ⟨⟨h.1,fun ym => h.2 (P.trans y m x ym (min x))⟩,h.2⟩⟩
      rw [eq] at lose
      exact ⟨x,lose⟩
  · exact ⟨m,l⟩

def bottom (P : Order X) : Order (Option X) where
  le
    | none, _ => true
    | some _, none => false
    | some x, some y => P.le x y
  refl := by rintro (_|x); exact rfl; exact P.refl x
  trans := by
    rintro (_|x) (_|y) (_|z) <;> simp
    exact P.trans x y z
  antisymm := by
    rintro (_|x) (_|y) <;> simp
    exact P.antisymm x y

def embed (A : Hand X) : Hand (Option X)
  | none => False
  | some x => A x

theorem transport (h : Result P A t) : Result (bottom P) (embed A) t := by
  induction h with
  | @win A x hx _ ih =>
    exact .win (x := some x) hx (by
      have e : cut (bottom P) (embed A) (some x) = embed (cut P A x) := by
        funext j; cases j <;> simp [cut,embed,bottom]
      rw [e]; exact ih)
  | @lose A _ ih =>
    refine .lose ?_
    rintro (_|x) hx
    · exact False.elim hx
    · have e : cut (bottom P) (embed A) (some x) = embed (cut P A x) := by
        funext j; cases j <;> simp [cut,embed,bottom]
      rw [e]
      exact ih x hx

theorem old (P : Order X) (x : X) :
    cut (bottom P) full (some x) = embed (cut P full x) := by
  funext j; cases j <;> simp [cut,full,bottom,embed]

theorem fresh (P : Order X) : cut (bottom P) full none = embed full := by
  funext j; cases j <;> simp [cut,full,bottom,embed]

theorem theorem18 (xs : List X) (c : Covers xs) (P : Order X) :
    (∀ y, (bottom P).le none y = true) ∧
    (∃ x, Move (bottom P) x) ∧
    ∀ x, Move (bottom P) x → (x ≠ none ↔ Result P full true) := by
  refine ⟨fun _ => rfl, minimumWins (none :: xs.map some) ?_ _ none (fun _ => rfl),?_⟩
  · rintro (_|i)
    · simp
    · simp [c i]
  intro x h
  unfold Move at h
  cases x with
  | none =>
    rw [fresh] at h
    exact ⟨fun n => False.elim (n rfl),fun w => False.elim (unique (transport w) h)⟩
  | some i =>
    rw [old] at h
    refine ⟨fun _ => (total xs c P full).resolve_right ?_,fun _ => by simp⟩
    intro l
    cases l with | lose f => exact unique (transport (f i trivial)) h
end Steal.Order
