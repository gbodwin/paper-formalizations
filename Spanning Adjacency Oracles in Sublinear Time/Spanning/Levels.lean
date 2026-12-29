import Spanning.Hierarchy
import Spanning.Decoder

/-! Section 6, pages 24–25. The schedule supplies sampled neighbor lists
and the selected cluster IDs for each zero-based round. These choices may
be arbitrary for the stretch proof. -/
namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n}

structure Schedule (I : Input n) where
  rounds : ℕ
  positive : 0 < rounds
  selected : ℕ → Vertex n → Bool
  sample : ℕ → Vertex n → List (Vertex n)
  valid : ∀ t v w, w ∈ sample t v → w ∈ I.neighbors v

abbrev Labels (n : ℕ) := Vertex n → Option (Vertex n)

def group (a : Labels n) (c : Vertex n) :=
  univ.filter fun v => a v = some c

theorem mem_group {a : Labels n} {v c : Vertex n} :
    v ∈ group a c ↔ a v = some c := by simp [group]

variable (p : Schedule I)

def chosen (t : ℕ) (c : Vertex n) := decide (t+1 < p.rounds) && p.selected t c

def live (t : ℕ) (a : Labels n) (v : Vertex n) :=
  ((a v).map (chosen p t)).getD false

def pick (t : ℕ) (a : Labels n) (v : Vertex n) :=
  (p.sample t v).find? (live p t a)

def advance (t : ℕ) (a : Labels n) : Labels n := fun v =>
  if a v = none then none
  else if live p t a v then a v else (pick p t a v).bind a

def start : ℕ → Labels n
| 0 => some
| t+1 => advance p t (start t)

def joins (t : ℕ) (v w : Vertex n) :=
  start p t v ≠ none ∧ live p t (start p t) v = false ∧ pick p t (start p t) v = some w

theorem first {t : ℕ} {a : Labels n} {v w : Vertex n} (q : pick p t a v = some w) :
    w ∈ p.sample t v ∧ live p t a w = true := by
  exact ⟨List.mem_of_find?_eq_some q,List.find?_some q⟩

theorem live_eq {t : ℕ} {a : Labels n} {v c : Vertex n} (z : a v = some c) :
    live p t a v = chosen p t c := by simp [live,z]

theorem inactive {t : ℕ} {v : Vertex n} (h : start p t v = none) :
    start p (t+1) v = none := by rw [start,advance,ite_eq_left h]

theorem stayed {t : ℕ} {v c : Vertex n} (z : start p t v = some c)
    (yes : chosen p t c = true) : start p (t+1) v = some c := by
  have ok := (live_eq p (t := t) z).trans yes
  rw [start,advance,ite_eq_right (by simp [z]),ite_eq_left ok,z]

theorem parent {t : ℕ} {v c : Vertex n} (z : start p (t+1) v = some c) :
    chosen p t c = true ∧ (start p t v = some c ∨
      ∃ w, start p t w = some c ∧ joins p t v w) := by
  rw [start,advance] at z
  split at z
  · contradiction
  next active =>
    split at z
    next yes => exact ⟨(live_eq p (t := t) z).symm.trans yes,.inl z⟩
    next no =>
      obtain ⟨w,e,h⟩ := Option.bind_eq_some_iff.mp z
      exact ⟨(live_eq p (t := t) h).symm.trans (first p e).2,
        .inr ⟨w,h,active,Bool.eq_false_iff.mpr no,e⟩⟩

end Spanning.Levels
