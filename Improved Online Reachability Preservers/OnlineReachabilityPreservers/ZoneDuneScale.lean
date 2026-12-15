import OnlineReachabilityPreservers.ZoneDuneCount

/-! The small path-budget range has no dependence on the cutoff. Choose suffix length from the vertex and path budgets alone. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}

def Region (n p : ℕ) := 40000*p ≤ n ∧ 20000000*p^3 ≤ n^2

theorem region (hp : 0 < p) (small : 1600000000*p^3 ≤ n^2) : Region n p := by
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 1600000000*p^2 := by ring
      _ ≤ 1600000000*p^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
      _ ≤ n^2 := small
  exact (Nat.mul_le_mul_right _ (by decide : 20000000 ≤ 1600000000)).trans small

theorem scale (room : Region n p) (hp : 0 < p) (tall : 8*n ≤ M) :
    ∃ L, 0 < L ∧ 20*(p*(2000*L)) ≤ n ∧ 1000*(2*p^2) ≤ M*L := by
  obtain ⟨a,b⟩ := room
  let L := n/(40000*p)
  have d : 0 < 40000*p := by omega
  have pos : 0 < L := Nat.div_pos a d
  have floor : 40000*p*L ≤ n := Nat.mul_div_le _ _
  have upper : n ≤ 80000*p*L := by
    have lt : n < 40000*p*(L+1) := Nat.lt_mul_div_succ n d
    rw [Nat.mul_succ] at lt
    have le : 40000*p ≤ 40000*p*L := Nat.le_mul_of_pos_right _ pos
    rw [show 80000*p*L = 2*(40000*p*L) by ring]
    omega
  refine ⟨L,pos,by convert floor using 1;ring,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 80000*p)
  calc
    _ = 8*(20000000*p^3) := by ring
    _ ≤ 8*n^2 := Nat.mul_le_mul_left _ b
    _ = 8*n*n := by ring
    _ ≤ M*(80000*p*L) := Nat.mul_le_mul tall upper
    _ = _ := by ring

theorem capacity (hp : 0 < p) (tall : 8*p ≤ M) : 31*M ≤ 8*(4*M/p*p) := by
  have le := Nat.lt_mul_div_succ (4*M) hp
  rw [Nat.mul_succ,mul_comm p] at le
  omega

def Share (n s M K : ℕ) :=
  480*M ≤ 1000*K ∧ (3*n ≤ 5*s → 534*M ≤ 1000*K) ∧
  (17*n ≤ 20*s → 556*M ≤ 1000*K)

theorem share {R u : ℕ} (tall : 8*n ≤ M) (budget : s ≤ n)
    (base : M ≤ R + 3*(n-s)) (tail : 20*u ≤ n)
    (paid : 4949*(20*R) ≤ 125000*K + 4949*(41*s + 25*u)) :
    Share n s M K := by
  unfold Share
  omega

end OnlineReachabilityPreservers.Detour.Dune
