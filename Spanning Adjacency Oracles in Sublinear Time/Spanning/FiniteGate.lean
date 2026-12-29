import Spanning.FiniteGrid

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Random Bounds
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

def near (a : Live (Vertex n)) (b L : ℕ) (x : Vertex n) :=
  let c := enc L (a.table.count (a.names x))
  decide ((enc L (2^b)).val ≤ c.val ∧ c.val < (hi L b).val)

def inc (L : ℕ) (x : Bool) := enc L (if x then 1 else 0)

def mult (a : Live (Vertex n)) (b L : ℕ) (e : Edge n) :=
  plus (inc L (near a b L e.1)) (inc L (near a b L e.2))

def use (a : Live (Vertex n)) (b L : ℕ) (e : Edge n) :=
  let x := a.names e.1
  let y := a.names e.2
  let c := min (enc L (a.table.count x)).val (enc L (a.table.count y)).val
  decide (x ≠ y ∧ (enc L (2^b)).val ≤ c ∧ c < (hi L b).val)

theorem lo_eq (h : Limits n L R) (row : b < L) :
    (enc L (2^b)).val = 2^b :=
  exact_enc (smaller (space h).shift (Nat.pow_le_pow_right (by decide) (by omega)))

theorem near_eq (h : Limits n L R) (z : Safe a H b L f) (row : b < L) (x : Vertex n) :
    near a b L x = isHere a b x := by
  have c := ((fields z (space h)).2.2.2 (a.names x)).2
  unfold near isHere
  dsimp only
  rw [lo_eq h row,exact_enc c,hi_eq h row]

theorem mult_eq (h : Limits n L R) (z : Safe a H b L f) (row : b < L) (e : Edge n) :
    (mult a b L e).val = countEnds (view a) b e := by
  have eq (x : Bool) : (inc L x).val = if x then 1 else 0 := by
    cases x
    · exact zero L
    · exact one L
  unfold mult
  rw [near_eq h z row,near_eq h z row]
  rw [plus_eq,eq,eq]
  · rfl
  · rw [eq,eq]
    apply smaller (within h).1
    have p := h.nLarge
    split <;> split <;> omega

theorem use_eq (h : Limits n L R) (z : Safe a H b L f) (row : b < L) (e : Edge n) :
    use a b L e = hit (view a) b e := by
  have c := (fields z (space h)).2.2.2
  unfold use
  dsimp only
  rw [lo_eq h row,hi_eq h row,exact_enc (c (a.names e.1)).2,exact_enc (c (a.names e.2)).2]
  rfl

end Spanning.Memory.Register
