import Spanning.FiniteBit

namespace Spanning.Memory.Register
open Bounds Random
variable {n L : ℕ}

def size (m : W L) : ℕ → W L → W L → CPU.Task (Option (W L))
| 0, k, a => ⟨if a < m then none else some k,2⟩
| t+1, k, a =>
  if a < m then
    let r := size m t (plus k (enc L 1)) (plus a a)
    ⟨r.val,7+r.steps⟩
  else ⟨some k,2⟩

def erase (x : CPU.Task (Option (W L))) : CPU.Task (Option ℕ) :=
  ⟨x.val.map Fin.val,x.steps⟩

theorem task_ext {A : Type} {x y : CPU.Task A} (a : x.val = y.val) (b : x.steps = y.steps) :
    x = y := by cases x; cases y; congr

def Same (m : W L) (d : ℕ) := ∀ x ≤ 2^(L+L), x < m.val ↔ x < d

theorem limit (L d : ℕ) : Same (enc L (min d (2^(L+L)+1))) d := by
  have z : Fits L (2^(L+L)+1) := by
    apply smaller (fits_pow (by decide : 2 ≤ 8))
    rw [pow_add,sq]
    have p := Nat.mul_pos (Nat.two_pow_pos L) (Nat.two_pow_pos L)
    omega
  intro x h
  rw [exact_enc (smaller z (min_le_right ..))]
  omega

theorem width_steps (s : Space n L) {m : W L} {d : ℕ} (ok : Same m d)
    (t : ℕ) (k a : W L) (le : k.val+t ≤ L+L) (eq : a.val = 2^k.val) :
    erase (size m t k a) = CPU.doubleLoop d t k.val a.val := by
  induction t generalizing k a with
  | zero =>
    have e : a < m ↔ a.val < d := ok _ (by rw [eq]; exact Nat.pow_le_pow_right (by decide) (by omega))
    by_cases h : a < m
    · apply task_ext <;> simp [erase,size,CPU.doubleLoop,CPU.lt,CPU.test,h,e.mp h]
    · apply task_ext <;> simp [erase,size,CPU.doubleLoop,CPU.lt,CPU.test,h,mt e.mpr h]
  | succ t ih =>
    have f : 2^(k.val+1) ≤ 2^(L+L) := Nat.pow_le_pow_right (by decide) (by omega)
    have e : a < m ↔ a.val < d := ok _ (by rw [eq]; exact Nat.pow_le_pow_right (by decide) (by omega))
    by_cases h : a < m
    · have p : (plus a a).val = 2^(k.val+1) := by
        have r : a.val+a.val = 2^(k.val+1) := by rw [eq,pow_succ]; omega
        rw [plus_eq (smaller s.shift (r.le.trans f)),r]
      have q : (plus k (enc L 1)).val = k.val+1 := by
        rw [plus_eq (by rw [one]; exact smaller s.shift (Nat.lt_two_pow_self.le.trans f)),one]
      have i := ih (plus k (enc L 1)) (plus a a) (by rw [q]; omega) (by rw [q,p])
      rw [q,p,pow_succ,← eq,Nat.mul_two] at i
      apply task_ext <;> simp only [erase,size,h,ite_true,CPU.doubleLoop,CPU.seq_val,
        CPU.seq_steps,CPU.lt,CPU.test,decide_eq_true_eq,e.mp h,CPU.add,CPU.iterate,← i]
      omega
    · apply task_ext <;> simp [erase,size,CPU.doubleLoop,CPU.lt,CPU.test,h,mt e.mpr h]

end Spanning.Memory.Register
