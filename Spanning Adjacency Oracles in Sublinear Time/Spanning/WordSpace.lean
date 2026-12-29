import Spanning.WordCaps

namespace Spanning.Memory.Bounds
open Sampling Sampling.Machine Random CPU
variable {n L R b f : ℕ} {a : Live (Vertex n)} {H : RAM.Heap}

structure Space (n L : ℕ) : Prop where
  total : Fits L (n+L)
  headers : Fits L (L*(n*n))
  entries : Fits L (L*n)
  links : Fits L (n+(n+L)*2^L)
  nodes : Fits L ((n+L)*(height n+1))
  shift : Fits L (2^(L+L))
  retry : Fits L (128*L)

theorem space (h : Limits n L R) : Space n L := by
  obtain ⟨lp,ls,nn,_⟩ := h.basic
  have l := ls.trans nn
  have t : Fits L (100000000 * 2^L) := by simpa using
    (fits_pow (L := L) (by decide : 1 ≤ 8))
  have u : Fits L (100000000 * (2^L)^2) := fits_pow (by decide)
  have x : n+L ≤ 2*2^L := by omega
  have y : height n+1 ≤ 3*2^L := by rw [show height n = L+L by rw [h.lg]; rfl]; omega
  have p : 2^L ≤ (2^L)^2 := by simpa using
    (Nat.pow_le_pow_right (Nat.two_pow_pos L) (by decide : 1 ≤ 2))
  constructor
  · exact smaller t (by omega)
  · apply smaller (fits_pow (by decide : 3 ≤ 8))
    apply (Nat.mul_le_mul l (Nat.mul_le_mul nn nn)).trans
    rw [← mul_assoc,← sq,← pow_succ]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · apply smaller u
    rw [sq]
    exact (Nat.mul_le_mul l nn).trans (Nat.le_mul_of_pos_left _ (by decide))
  · apply smaller u
    have q := Nat.mul_le_mul_right (2^L) x
    rw [mul_assoc,← sq] at q
    omega
  · apply smaller u
    apply (Nat.mul_le_mul x y).trans
    rw [mul_mul_mul_comm,← sq]
    exact Nat.mul_le_mul_right _ (by decide)
  · apply smaller u
    rw [pow_add,sq]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · exact smaller t (by omega)

theorem fields (h : Safe a H b L f) (s : Space n L) :
    Fits L a.table.mem.last ∧ Fits L H.top ∧
    (∀ p, Fits L (a.table.mem.tail p) ∧ Fits L (H.cells p).left ∧ Fits L (H.cells p).right) ∧
    ∀ x, Fits L (a.table.head x) ∧ Fits L (a.table.count x) := by
  have z := smaller s.links ((Nat.le_add_right ..).trans h.links)
  have w := smaller s.nodes ((Nat.le_add_right ..).trans h.nodes)
  exact ⟨z,w,fun i => ⟨smaller z (h.live.links i),smaller w (h.heap i).1,
    smaller w (h.heap i).2⟩,fun x => ⟨smaller z (h.live.heads x),smaller z (h.live.count x)⟩⟩

theorem mass_cap (h : Rows a.index n) (k : ℕ) :
    cumulative (weightsAt a.index) k ≤ k*(n*n) := by
  induction k with
  | zero => simp [cumulative]
  | succ k ih =>
    rw [cumulative_step,Nat.succ_mul]
    exact Nat.add_le_add ih (h.weights _)

theorem prefix_cap (h : Safe a H b L f) (s : Space n L) (x : ℕ) {k : ℕ} (le : k ≤ L) :
    Fits L (header a.index x k).val.mass := by
  rw [(header_spec _ _ _).1,scan_eq]
  exact smaller s.headers ((mass_cap h.live.rows k).trans (Nat.mul_le_mul_right _ le))

end Spanning.Memory.Bounds
