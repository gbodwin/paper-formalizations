import Spanning.WordLoop

namespace Spanning.Memory.Bounds
open Sampling Sampling.Machine Random
variable {n L R : ℕ}

def width (L : ℕ) := 30+8*L
def Fits (L x : ℕ) := x < 2^width L

theorem smaller {x y : ℕ} (h : Fits L y) (e : x ≤ y) : Fits L x := e.trans_lt h

theorem fits_pow {k : ℕ} (le : k ≤ 8) : Fits L (100000000*(2^L)^k) := by
  unfold Fits width
  rw [pow_add,Nat.mul_comm 8,pow_mul]
  have hp : 1 ≤ 2^L := Nat.two_pow_pos _
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp le)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))

structure Limits (n L R : ℕ) : Prop where
  nLarge : 2 ≤ n
  lg : L = Nat.clog 2 n
  rp : 1 ≤ R
  Rs : R ≤ L*(n+1)

theorem Limits.basic (h : Limits n L R) : 1 ≤ L ∧ L ≤ n ∧ n ≤ 2^L ∧ R ≤ 2*(2^L)^2 := by
  have a : 1 ≤ L := h.lg.symm ▸ Nat.clog_pos (by decide : 1 < 2) h.nLarge
  have e : L ≤ n := by rw [h.lg]; exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have f : n ≤ 2^L := by rw [h.lg]; exact Nat.le_pow_clog (by decide) _
  refine ⟨a,e,f,h.Rs.trans ?_⟩
  exact (Nat.mul_le_mul (e.trans f) (by omega : n+1 ≤ 2*2^L)).trans_eq (by ring)

theorem tape_cap (h : Limits n L R) :
    Fits L (verticesTried n L R) ∧ Fits L (Port.depth n L R) ∧ Fits L (bits n L R) := by
  obtain ⟨lp,ls,nn,rs⟩ := h.basic
  let N := 2^L
  have l : L ≤ N := ls.trans nn
  have t : verticesTried n L R ≤ 15840*N^5 := by
    apply (tried_le (by omega) lp h.rp).trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 7920 nn)
      (Nat.pow_le_pow_left l 2)) rs).trans_eq
    dsimp [N]
    ring
  have u : 1 ≤ N^5 := Nat.one_le_pow 5 N (by omega)
  have d : Port.depth n L R ≤ 79201*N^5 := by unfold Port.depth; omega
  have a : bits n L R ≤ 20275456*N^7 := by
    apply (Nat.mul_le_mul d (Nat.mul_le_mul (Nat.add_le_add l l) (Nat.mul_le_mul_left 128 l))).trans_eq
    ring
  dsimp only [N] at t d a
  exact ⟨smaller (fits_pow (by decide : 5 ≤ 8)) (by omega),
    smaller (fits_pow (by decide : 5 ≤ 8)) (by omega),
    smaller (fits_pow (by decide : 7 ≤ 8)) (by omega)⟩

theorem batches_cap (h : Limits n L R) {b : ℕ} (s : b ≤ L) :
    Fits L (2^(b+1)) ∧ Fits L R ∧ Fits L (L*99) ∧ Fits L (State.lengthAt R (L*99) b) := by
  obtain ⟨lp,ls,nn,rs⟩ := h.basic
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) s
  rw [pow_succ]
  have a : State.lengthAt R (L*99) b ≤ 594*(2^L)^4 := by
    rw [State.lengthAt,pow_succ]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2^b*2+1 ≤ 3*2^L) rs)
      (Nat.mul_le_mul_right 99 (ls.trans nn))).trans_eq
    ring
  have f : Fits L (100000000 * 2^L) := by simpa using
    (fits_pow (L := L) (by decide : 1 ≤ 8))
  exact ⟨smaller f (by omega),smaller (fits_pow (by decide : 2 ≤ 8)) (by omega),
    smaller f (by omega),smaller (fits_pow (by decide : 4 ≤ 8)) (by omega)⟩

end Spanning.Memory.Bounds
