import Spanning.WordSpace

namespace Spanning.Memory.Bounds
open Sampling Random CPU
variable {n L R k : ℕ} {a : Index (Vertex n)}

theorem within (h : Limits n L R) :
    Fits L n ∧ Fits L (n*n) := by
  have t := space h
  exact ⟨smaller t.total (Nat.le_add_right ..),
    smaller t.headers (Nat.le_mul_of_pos_left _ h.basic.1)⟩

theorem bin_lt (h : Limits n L R) (I : Input n) (x : Vertex n) (z : I.degree x ≠ 0) :
    Nat.log 2 (I.degree x) < L ∧ Fits L (I.degree x+1) :=
  ⟨Nat.log_lt_of_lt_pow z ((I.degree_small x).trans_le h.basic.2.2.1),
    smaller (within h).1 (I.degree_small x)⟩

theorem row_write (h : Limits n L R) {i : ℕ} (p : i < L) (r : Rows a k)
    (D : ℕ) (d : D < n) (kn : k < n) :
    Fits L ((a i).count+1) ∧ Fits L ((a i).weight+D) ∧
    Fits L (CPU.address n i (a i).count).val ∧
    ∀ x : Vertex n, Fits L (CPU.address n i x.val).val := by
  have c := (r.counts i).trans_lt kn
  have t : (a i).weight + D ≤ n*n := by
    apply (Nat.add_le_add (r.weights i) d.le).trans
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ kn
  exact ⟨smaller (within h).1 c,smaller (within h).2 t,
    smaller (space h).entries (address_safe _ _ _ _ p c).le,
    fun x => smaller (space h).entries (address_safe _ _ _ _ p x.isLt).le⟩

theorem row_erase (h : Limits n L R) {i : ℕ} (p : i < L) (r : Rows a n)
    (D : ℕ) (x : Vertex n) :
    Fits L ((a i).count-1) ∧ Fits L ((a i).weight-D) ∧
    Fits L (CPU.address n i ((a i).count-1)).val ∧
    Fits L (CPU.address n i ((a i).pos x)).val ∧
    ∀ y : Vertex n, Fits L (CPU.address n i y.val).val := by
  have c := r.counts i
  have t := h.nLarge
  have q : (a i).count-1 < n := by omega
  exact ⟨smaller (within h).1 q.le,
    smaller (within h).2 ((Nat.sub_le ..).trans (r.weights i)),
    smaller (space h).entries (address_safe _ _ _ _ p q).le,
    smaller (space h).entries (address_safe _ _ _ _ p (r.positions i x)).le,
    fun y => smaller (space h).entries (address_safe _ _ _ _ p y.isLt).le⟩

end Spanning.Memory.Bounds
