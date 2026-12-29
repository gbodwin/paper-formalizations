import Spanning.FiniteSearch

namespace Spanning.Memory.Register
open Bounds Random
variable {n L j w : ℕ}

def decode (m : W L) (a : Rect j w) : CPU.Task (Option (W L)) :=
  let z := size m w (enc L 0) (enc L 1)
  match z.val with
  | none => ⟨none,z.steps+1⟩
  | some k =>
    if h : k.val ≤ w then
      let y := rows m (trim h a) j
      ⟨y.val,z.steps+3+y.steps⟩
    else ⟨none,z.steps+3⟩

theorem decode_eq (s : Space n L) {m : W L} {d : ℕ} (ok : Same m d)
    (a : Rect j w) (le : w ≤ L+L) :
    erase (decode m a) = CPU.decode d a := by
  have i := width_steps s ok w (enc L 0) (enc L 1) (by rw [zero,zero_add]; exact le)
    (by rw [zero,one,pow_zero])
  rw [zero,one] at i
  rw [decode,CPU.decode,← i]
  simp only [erase]
  cases (size m w (enc L 0) (enc L 1)).val with
  | none => rfl
  | some k =>
    simp only [Option.map_some]
    by_cases h : k.val ≤ w
    · rw [dite_eq_left h,dite_eq_left h,← rows_eq s ok (trim h a) (h.trans le)]
      rfl
    · simp [h]

end Spanning.Memory.Register
