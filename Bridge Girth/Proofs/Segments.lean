import Mirrors
set_option autoImplicit false
namespace Bridge.Clean.Time.Trace
open Dye
variable {X Y P : Type} {s : List X}

abbrev Seq (X : Type) := Nat → X
def push (x : X) (v : Seq X) : Seq X
  | 0 => x
  | i+1 => v i

def runs (a : Mat X) (n : Nat) (x y : X) (v : Seq X) :=
  v 0=x ∧ v n=y ∧ ∀ i, i<n → 0<a (v i) (v (i+1))

def sumPath (s : List X) (a : Mat X) : Nat → X → X → (Seq X → Nat) → Nat
  | 0, x, _, f => f (fun _ => x)
  | 1, x, y, f => a x y * f (push x (fun _ => y))
  | n+2, x, y, f => total s (fun z => a x z * sumPath s a (n+1) z y (fun v => f (push x v)))

variable {a : Mat X} {n i j : Nat} {x y : X}

theorem recur (l : List X) (a : Mat X) (hn : 0<n) (x y : X) (f : Seq X → Nat) :
    sumPath l a (n+1) x y f =
      total l (fun z => a x z * sumPath l a n z y (fun v => f (push x v))) := by
  cases n with
  | zero => omega
  | succ => rfl

theorem pathLe (l : List X) (hn : 0<n) {f g : Seq X → Nat}
    (test : ∀ v, runs a n x y v → f v ≤ g v) :
    sumPath l a n x y f ≤ sumPath l a n x y g := by
  induction n generalizing x f g with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      simp only [sumPath]
      by_cases z : 0<a x y
      · apply Nat.mul_le_mul_left
        apply test
        exact ⟨rfl,rfl,fun i h => by rw [show i=0 by omega]; exact z⟩
      simp [show a x y=0 by omega]
    rw [recur l a (show 0<n by omega),recur l a (show 0<n by omega)]
    apply mon; intro z _
    by_cases p : 0<a x z
    · apply Nat.mul_le_mul_left
      apply ih (by omega)
      rintro v ⟨b,c,d⟩
      apply test
      refine ⟨rfl,c,?_⟩
      intro i h
      cases i with
      | zero => change 0<a x (v 0); rw [b]; exact p
      | succ i => exact d i (by omega)
    simp [show a x z=0 by omega]

theorem pathSum (l : List X) (a : Mat X) (hn : 0<n) (x y : X)
    (u : List Y) (f : Seq X → Y → Nat) :
    sumPath l a n x y (fun v => total u (f v)) =
    total u (fun i => sumPath l a n x y (fun v => f v i)) := by
  induction n generalizing x f with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n; simp only [sumPath,scale]
    simp only [recur l a (show 0<n by omega)]
    have eq' : ∀ z, sumPath l a n z y (fun v => total u (f (push x v))) =
        total u (fun i => sumPath l a n z y (fun v => f (push x v) i)) :=
      fun z => ih (by omega) z (fun v => f (push x v))
    simp only [eq',← scale]
    rw [swap]

theorem pathConst (l : List X) (a : Mat X) (hn : 0<n) (x y : X) (c : Nat) :
    sumPath l a n x y (fun _ => c) = pow l a n x y * c := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n; rfl
    have h : 0<n := by omega
    rw [recur _ _ h,step _ _ h]
    simp only [ih h,mul,← scaleR,Nat.mul_assoc]

theorem atStart (l : List X) (a : Mat X) (hn : 0<n) (x y : X) (f : X → Nat) :
    sumPath l a n x y (fun v => f (v 0)) = pow l a n x y * f x := by
  rw [← pathConst _ _ hn]
  apply Nat.le_antisymm <;> apply pathLe _ hn <;> intro v m <;> rw [m.1] <;> exact Nat.le_refl _

theorem skip (l : List X) (a : Mat X) (hi : 0<i) (hn : 0<n) (x y : X)
    (f : Seq X → Nat) :
    sumPath l a (i+n) x y (fun v => f (fun j => v (i+j))) =
    total l (fun z => pow l a i x z * sumPath l a n z y f) := by
  induction i generalizing x with
  | zero => omega
  | succ i ih =>
    rw [Nat.succ_add,recur _ _ (show 0<i+n by omega)]
    by_cases e : i=0
    · subst i; simp only [Nat.zero_add,Nat.succ_add,push,pow]
    have q : 0<i := by omega
    rw [step _ _ q]
    simp only [Nat.succ_add,push,ih q,mul,← scale,← scaleR,Nat.mul_assoc]
    rw [swap]

theorem markedPath (l : List X) (a R : Mat X) (x y : X) (hj : 0<j) (hn : 0<n) :
    sumPath l a (j+n) x y (fun v => R (v 0) (v j)) =
    total l (fun z => pow l a j x z * (pow l a n z y * R x z)) := by
  have eq : sumPath l a (j+n) x y (fun v => R (v 0) (v j)) =
      sumPath l a (j+n) x y (fun v => R x (v j)) := by
    apply Nat.le_antisymm <;> apply pathLe _ (by omega) <;> intro v m <;> rw [m.1] <;>
      exact Nat.le_refl _
  rw [eq]
  apply Eq.trans (skip l a hj hn x y (fun v => R x (v 0)))
  apply Dye.eq; intro z _
  rw [atStart l a hn z y (R x)]
end Bridge.Clean.Time.Trace
