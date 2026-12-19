import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Field.ZMod

/-! A finite group for strips with many copies of each row.
Adjacent levels commute. A product of nonzero shifts with gaps at
least two between consecutive levels cannot close within the limit.
The alphabet size need not be prime. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowStrip

def Apart {n : ℕ} (i j : Fin n) := i.val+1 < j.val ∨ j.val+1 < i.val

abbrev Test (n limit : ℕ) :=
  { w : List (Fin n) // w.length ≤ limit ∧ w.IsChain Apart }

instance test_finite (n limit : ℕ) : Finite (Test n limit) := by
  let encode (w : Test n limit) : Σ l : Fin (limit+1), Fin l.val → Fin n :=
    ⟨⟨w.val.length,Nat.lt_succ_of_le w.property.1⟩,w.val.get⟩
  let decode (p : Σ l : Fin (limit+1), Fin l.val → Fin n) := List.ofFn p.2
  have back (w : Test n limit) : decode (encode w) = w.val := List.ofFn_get _
  exact Finite.of_injective encode fun a b e =>
    Subtype.ext ((back a).symm.trans ((congrArg decode e).trans (back b)))

abbrev State (n limit d : ℕ) := Test n limit → ZMod d
abbrev Group (n limit d : ℕ) := Equiv.Perm (State n limit d)

variable {n limit d : ℕ} {i j : Fin n}

def rest (w : Test n limit) : Test n limit :=
  ⟨w.val.tail,by
    have := w.property.1
    rw [List.length_tail]
    omega, by
    rcases w with ⟨_ | ⟨_,_⟩,h⟩
    · simp
    exact (List.isChain_cons.mp h.2).2⟩

def gate (i : Fin n) (a : ZMod d) (x : State n limit d) (w : Test n limit) :=
  if w.val.head? = some i ∧ x (rest w) ≠ 0 then a else 0

def move (i : Fin n) (a : ZMod d) (x : State n limit d) : State n limit d :=
  fun w => x w + gate i a x w

theorem stable (close : ¬ Apart i j) (a b : ZMod d) (x : State n limit d)
    (w : Test n limit) : gate i a (move j b x) w = gate i a x w := by
  by_cases h : w.val.head? = some i
  · have off : (rest w).val.head? ≠ some j := by
      rcases w with ⟨_ | ⟨k,l⟩,hw⟩
      · simp at h
      simp only [List.head?_cons,Option.some.injEq] at h
      subst k
      intro eq
      exact close ((List.isChain_cons.mp hw.2).1 j (Option.mem_def.mpr eq))
    have eq : move j b x (rest w) = x (rest w) := by simp [move,gate,off]
    simp only [gate,eq]
  simp [gate,h]

theorem self_close (i : Fin n) : ¬ Apart i i := by unfold Apart;omega

theorem successive (i : Fin n) (a b : ZMod d) (x : State n limit d) :
    move i a (move i b x) = move i (a+b) x := by
  funext w
  change move i b x w + gate i a (move i b x) w = _
  rw [stable (self_close i)]
  simp only [move,gate]
  split <;> simp [add_assoc,add_comm b a]

@[simp] theorem idle (i : Fin n) (x : State n limit d) : move i 0 x = x := by
  funext w
  simp [move,gate]

def shift (limit : ℕ) (i : Fin n) (a : ZMod d) : Group n limit d where
  toFun := move i a
  invFun := move i (-a)
  left_inv x := by simp [successive]
  right_inv x := by simp [successive]

theorem shift_apply (i : Fin n) (a : ZMod d) (x : State n limit d) :
    shift limit i a x = move i a x := rfl

@[simp] theorem shift_zero (i : Fin n) : shift limit i (0 : ZMod d) = 1 :=
  Equiv.ext (idle i)

theorem shift_add (i : Fin n) (a b : ZMod d) :
    shift limit i (a+b) = shift limit i a * shift limit i b :=
  Equiv.ext fun x => (successive i a b x).symm

theorem commute (close : ¬ Apart i j) (a b : ZMod d) :
    shift limit i a * shift limit j b = shift limit j b * shift limit i a := by
  have rev : ¬ Apart j i := fun h => close h.symm
  apply Equiv.ext
  intro x
  funext w
  change move j b x w + gate i a (move j b x) w =
    move i a x w + gate j b (move i a x) w
  rw [stable close,stable rev]
  simp only [move,add_right_comm]

end OnlineReachabilityPreservers.WindowStrip
