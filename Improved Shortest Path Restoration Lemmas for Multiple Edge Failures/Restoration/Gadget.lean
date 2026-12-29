import Restoration.Travel

namespace Restoration.Gadget

variable {k r : ℕ}

def span (r : ℕ) := 4*2^r + 1
def start (r i : ℕ) := (2*i)*span r
def scale (j : ℕ) := 2^(j/2)
def a (j : ℕ) := if j%2 = 0 then scale j else 4*scale j
def b (j : ℕ) := if j%2 = 0 then 4*scale j else scale j

theorem advance (r i : ℕ) : start r (i+1) = start r i + 2*span r := by
  unfold start
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]

theorem increasing (r : ℕ) : Monotone (start r) :=
  fun _ _ h => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

theorem range_scale (j : Fin r) : 0 < scale j ∧ 4 * scale j < span r := by
  unfold scale span
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j.val / 2 ≤ r)
  exact ⟨Nat.pow_pos (by decide), by omega⟩

theorem scale_strict {i j : ℕ} (lt : i < j) (parity : i%2 = j%2) :
    scale i < scale j := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : i/2 < j/2)

theorem offsets (j : Fin r) : 0 < a j ∧ a j < span r ∧ 0 < b j ∧ b j < span r := by
  have h := range_scale j
  unfold a b
  split <;> omega

theorem unique {j l : Fin r} (ha : a j = a l) (hb : b j = b l) : j = l := by
  have hj := range_scale j
  have hl := range_scale l
  have pair : j.val%2 = l.val%2 ∧ scale j = scale l := by
    unfold a at ha
    unfold b at hb
    split_ifs at ha hb <;> omega
  apply Fin.ext
  rcases lt_trichotomy j.val l.val with lt | eq | gt
  · exact ((scale_strict lt pair.1).ne pair.2).elim
  · exact eq
  · exact ((scale_strict gt pair.1.symm).ne pair.2.symm).elim

def L (c : Fin k × Fin r) := start r c.1 + a c.2
def R (c : Fin k × Fin r) := start r (c.1.val+1) - b c.2

theorem inside (i : Fin k) (j : Fin r) :
    start r i < L (i,j) ∧ L (i,j) < start r i + span r ∧
    start r i + span r < R (i,j) ∧ R (i,j) < start r (i.val+1) ∧
    start r (i.val+1) ≤ start r k := by
  have h := offsets j
  have t := increasing r (show i.val+1 ≤ k from i.isLt)
  simp only [L,R]
  have step := advance r i
  omega

theorem block_eq {i z : Fin k} {j l : Fin r} (h : L (i,j) = L (z,l)) : i = z := by
  have v := inside i j
  have w := inside z l
  apply Fin.ext
  rcases lt_trichotomy i.val z.val with lt | eq | gt
  · have := increasing r (show i.val+1 ≤ z.val from lt)
    omega
  · exact eq
  · have := increasing r (show z.val+1 ≤ i.val from gt)
    omega

def net (k r : ℕ) : Net (Fin k × Fin r) where
  n := start r k
  r := r
  left := L
  right := R
  order := by
    rintro ⟨i,j⟩
    have := inside i j
    omega
  top := by
    rintro ⟨i,j⟩
    have := inside i j
    omega
  distinct := by
    rintro ⟨i,j⟩ ⟨z,l⟩ ha hb
    have eq := block_eq ha
    subst z
    have hj := offsets j
    have hl := offsets l
    have step := advance r i
    simp only [L,R] at ha hb
    have ej : j = l := unique (by omega) (by omega)
    rw [ej]

theorem length_eq (k r : ℕ) : (net k r).outer.n = (2*k)*(2*span r) := by
  change 2*((2*k)*span r) = _
  rw [← Nat.mul_assoc, Nat.mul_comm 2 (2*k), Nat.mul_assoc]

end Restoration.Gadget
