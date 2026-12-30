import Extend22
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Jump
open Fintype
def dim (j : ℕ) := 4*2^j
def radix (j : ℕ) := 4^(8*dim j)
def edge (j : ℕ) := radix j^(2*dim j+6)

theorem large (j : ℕ) : 4≤dim j ∧ j<radix j ∧ 1<radix j := by
  have u : j<2^j := Nat.lt_pow_self (by decide)
  have v : 4≤dim j := Nat.le_mul_of_pos_right _ (by positivity)
  have w : 8*dim j<radix j := Nat.lt_pow_self (by decide)
  unfold dim at v w ⊢;omega

theorem nextDim (j : ℕ) : dim (j+1)=2*dim j := by unfold dim;rw [pow_succ];ring
theorem nextRadix (j : ℕ) : radix (j+1)=(radix j)^2 := by
  unfold radix;rw [nextDim,← pow_mul];ring_nf

theorem climb (j : ℕ) : edge j<edge (j+1) := by
  unfold edge;rw [nextRadix,nextDim,← pow_mul]
  exact pow_lt_pow_right₀ (large j).2.2 (by omega)

theorem cover (n : ℕ) : ∃ j, n≤edge j :=
  ⟨n,(large n).2.1.le.trans (Nat.le_self_pow (by omega : 2*dim n+6≠0) _)⟩

def ix (n : ℕ) := Nat.find (cover n)
def xi (n : ℕ) := radix (ix n)^6

theorem floor {n j} (h : n≤edge (j+1)) (p : edge j<n) : ix n=j+1 := by
  apply le_antisymm (Nat.find_min' (cover n) h)
  by_contra! z
  have a : n≤edge (ix n) := Nat.find_spec (cover n)
  exact (not_le.mpr p) (a.trans ((strictMono_nat_of_lt_succ climb).monotone (by unfold ix;omega)))

theorem coverXi (n : ℕ) (h : 2≤n) :
    ∃ F : Alphabet 2, F.modulus=n ∧ n≤card (Label F)*xi n := by
  have a := (large (ix n)).1
  exact supply (a:=dim (ix n)) (b:=radix (ix n))
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega)) h (Nat.find_spec (cover n))

theorem monoXi : Monotone xi := by
  intro i j h
  have a : ix i ≤ ix j := Nat.find_min' (cover i) (h.trans (Nat.find_spec (cover j)))
  have inc : StrictMono radix := strictMono_nat_of_lt_succ (by
    intro j
    rw [nextRadix,pow_two]
    have p := (large j).2.2
    exact lt_mul_of_one_lt_right (by omega) p)
  exact Nat.pow_le_pow_left (inc.monotone a) _

theorem exactXi (j : ℕ) : ix (edge j)=j := by
  apply le_antisymm (Nat.find_min' (cover _) le_rfl)
  exact (strictMono_nat_of_lt_succ climb).le_iff_le.mp (Nat.find_spec (cover _))
end Jump

end Tower
end
