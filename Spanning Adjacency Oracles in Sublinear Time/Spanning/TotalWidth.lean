import Spanning.TotalStartup

namespace Spanning.Total
open Memory Memory.Bounds Memory.Register
variable {L : ℕ}

theorem twice_fits (L : ℕ) : Fits L (2^L+2^L) := by
  apply smaller (fits_pow (by decide : 1 ≤ 8))
  rw [pow_one]
  omega

theorem width_register (m : W L) (le : m.val ≤ 2^L) (f : ℕ) (k a : W L) (h : k.val < a.val) :
    erase (Register.size m f k a) = CPU.doubleLoop m.val f k.val a.val := by
  induction f generalizing k a with
  | zero =>
    by_cases e : a < m
    · apply task_ext <;> simp [erase,Register.size,CPU.doubleLoop,CPU.lt,CPU.test,e,
        show a.val < m.val from e]
    · apply task_ext <;> simp [erase,Register.size,CPU.doubleLoop,CPU.lt,CPU.test,e,
        show ¬a.val < m.val from e]
  | succ f ih =>
    by_cases e : a < m
    · have z : a.val < m.val := e
      have i : (plus k (enc L 1)).val = k.val+1 := by
        rw [plus_eq (by rw [one]; exact smaller (twice_fits L) (by omega)),one]
      have j : (plus a a).val = a.val+a.val := plus_eq (smaller (twice_fits L) (by omega))
      have next := ih (plus k (enc L 1)) (plus a a) (by rw [i,j]; omega)
      rw [i,j] at next
      apply task_ext <;> simp only [erase,Register.size,e,ite_true,CPU.doubleLoop,CPU.seq_val,
        CPU.seq_steps,CPU.lt,CPU.test,decide_eq_true_eq,z,CPU.add,CPU.iterate,← next]
      omega
    · apply task_ext <;> simp [erase,Register.size,CPU.doubleLoop,CPU.lt,CPU.test,e,
        show ¬a.val < m.val from e]

end Spanning.Total
