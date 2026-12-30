import FiniteUpper
set_option autoImplicit false
namespace Bridge.Clean.Probability
open scoped Classical
open Dye
variable {W X Y : Type} {ws S : List W} {d t l n i : Nat}

theorem over (s : List X) (f : X → List Y) (g : Y → Nat) :
    total (s.flatMap f) g = total s (fun x => total (f x) g) := by
  induction s with
  | nil => simp
  | cons x s ih => simp [total,List.map_append,List.sum_append] at *;exact ih

theorem mapped (s : List X) (f : X → Y) (g : Y → Nat) :
    total (s.map f) g=total s (fun x => g (f x)) := by
  simp [total,Function.comp_def]

noncomputable def draw (s : List W) : Nat → List (List W)
| 0 => [[]]
| n+1 => s.flatMap (fun x => (draw (s.erase x) n).map (x::·))

def casesN (d : Nat) : Nat → Nat
| 0 => 1
| n+1 => d * casesN (d-1) n

theorem number (s : List W) (n : Nat) : (draw s n).length=casesN s.length n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [draw,casesN,List.length_flatMap,← Dye.const s]
    apply Dye.eq
    intro x i
    simp [ih,List.length_erase_of_mem i]

theorem uniform (s : List W) (n : Nat) (P : List W → Prop) :
    count (draw s (n+1)) P =
      total s (fun x => count (draw (s.erase x) n) (fun u => P (x::u))) := by
  rw [draw,← flags,over]
  apply Dye.eq
  intro x _
  rw [mapped,flags]

theorem pos (fit : n≤d) : 0<casesN d n := by
  induction n generalizing d with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega) (ih (by omega))
end Bridge.Clean.Probability
