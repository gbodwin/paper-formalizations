import Spanning.Dice
import Spanning.Incidence

/-! Explicit finite randomized process for §2.1. A batch contains the fresh
independent samples up to the failure threshold. Only the prefix through the
first success is used. The discarded suffix does not affect the next draw. -/
namespace Spanning.State
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

def first {A : Type} [DecidableEq A] {m : ℕ} (S : Finset A) (w : Fin m → A) : Option A :=
  let ids := univ.filter fun i => w i ∈ S
  if h : ids.Nonempty then some (w (ids.min' h)) else none

theorem first_some {A : Type} [DecidableEq A] {m : ℕ} {S : Finset A} {w : Fin m → A}
    {a : A} (eq : first S w = some a) : a ∈ S := by
  unfold first at eq
  dsimp only at eq
  split at eq
  · rename_i h
    rw [← Option.some.inj eq]
    exact (mem_filter.mp (min'_mem _ h)).2
  · contradiction

theorem first_none {A : Type} [DecidableEq A] {m : ℕ} {S : Finset A} {w : Fin m → A}
    (eq : first S w = none) : ∀ i, w i ∉ S := by
  intro i hi
  have h : (univ.filter fun j => w j ∈ S).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  simp [first,h] at eq

theorem no_tapes {A : Type} {m : ℕ} {E : Finset A}
    (empty : ¬(tapes E m).Nonempty) : E = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact empty ⟨fun _ => x, Fintype.mem_piFinset.mpr fun _ => hx⟩

structure RunState (V : Type) where
  cur : State V
  b : ℕ
  exit : ℕ → State V

def initial : RunState V := ⟨start,0,fun _ => start⟩

def advance (z : RunState V) : RunState V :=
  ⟨z.cur,z.b+1,fun i => if i=z.b then z.cur else z.exit i⟩

def change (z : RunState V) (e : V × V) : RunState V :=
  ⟨z.cur.merge e,z.b,z.exit⟩

def take (z : RunState V) : Option (V × V) → RunState V
| none => advance z
| some e => change z e

def lengthAt (R j b : ℕ) := (2^(b+1)+1)*R*j

def process (G : Graph V) (L R j : ℕ) : ℕ → RunState V → Dice (RunState V)
| 0, z => .done z
| fuel+1, z =>
  if z.b < L then
    let E := tapes (pool G z.cur z.b) (lengthAt R j z.b)
    if h : E.Nonempty then
      .roll E h fun w => process G L R j fuel
        (take z (first (successes G z.cur z.b) w))
    else process G L R j fuel (advance z)
  else .done z

variable {G : Graph V} {M L R j fuel : ℕ} {z : RunState V}

theorem Later.extend {s t : State V} {a : ℕ} {e : V × V}
    (l : Later a s t) (h : a ≤ t.smaller e) : Later a s (t.merge e) := by
  induction l with
  | done => exact .next h (.done _)
  | next p _ ih => exact .next p (ih h)

structure Valid (G : Graph V) (M L fuel : ℕ) (z : RunState V) : Prop where
  built : Built G z.cur
  past : Past G z.cur z.b M z.exit
  index : z.b ≤ L
  room : z.cur.roots.card + (L-z.b) ≤ fuel

theorem Valid.advance {z : RunState V} (v : Valid G M L (fuel+1) z) (lt : z.b < L)
    (ok : (successes G z.cur z.b).card ≤ M) : Valid G M L fuel (advance z) := by
  refine ⟨v.built,?_,lt,?_⟩
  · intro i hi
    change i < z.b + 1 at hi
    by_cases eq : i = z.b
    · subst i
      simpa [State.advance] using
        And.intro (Later.done (cutoff := 2^(z.b+1)) z.cur) ok
    · simpa [State.advance,eq] using v.past i (by omega)
  · have := v.room
    simp only [State.advance]
    omega

theorem Valid.change (v : Valid G M L (fuel+1) z) {e : V × V}
    (he : e ∈ successes G z.cur z.b) : Valid G M L fuel (change z e) := by
  obtain ⟨hg,ne,lo,_⟩ := mem_filter.mp he
  refine ⟨.add v.built hg ne,?_,v.index,?_⟩
  · intro i hi
    have h := v.past i hi
    exact ⟨h.1.extend (le_trans (Nat.pow_le_pow_right (by decide) hi) lo),h.2⟩
  · have := v.room
    have := z.cur.decrease e ne
    simp only [State.change]
    omega

theorem valid_initial (G : Graph V) (L M : ℕ) :
    Valid G M L (Fintype.card V + L) initial := by
  refine ⟨.init,?_,Nat.zero_le _,?_⟩
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  · simp [initial,start,roots]

end Spanning.State
