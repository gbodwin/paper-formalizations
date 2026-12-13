import OnlineReachabilityPreservers.ShortFullTails

/-! At a small path budget the losses from short tails and the charged
blocks together occupy at most n/10 incidences. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

open Detour.Fork

def Room (n p h : ℕ) := 200*(h+1)*p ≤ n ∧ 16000*(h+1)*p^3 ≤ n^2

theorem small (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows 3) (fit : Room n p h) (hp : 0 < p) {M : ℕ}
    (tall : 8*n ≤ M) (upper : (∑ i, (rows i).length) ≤ M) :
    10 * Crossing.cost rows (4*M/p) h ≤ n := by
  let L := n/(200*p)
  obtain ⟨a,b⟩ := fit
  have d : 0 < 200*p := by omega
  have le : h+1 ≤ L := (Nat.le_div_iff_mul_le d).mpr
    (by rw [show (h+1)*(200*p) = 200*(h+1)*p by ring];exact a)
  have large : p ≤ n := (Nat.le_mul_of_pos_left p (by omega : 0 < 200*(h+1))).trans a
  have width : 0 < 4*M/p := Nat.div_pos (by omega) hp
  have cap : M ≤ p*(4*M/p) := by
    have lt := Nat.lt_mul_div_succ (4*M) hp
    rw [Nat.mul_succ] at lt
    omega
  have bound := starts_bound ss free rich _ L (upper.trans cap) width
  have floor : 200*p*L ≤ n := Nat.mul_div_le _ _
  have short : n ≤ 400*p*L := by
    have lt : n < 200*p*(L+1) := Nat.lt_mul_div_succ n d
    rw [Nat.mul_succ] at lt
    have mul : 200*p ≤ 200*p*L := Nat.le_mul_of_pos_right _ (by omega)
    rw [show 400*p*L = 2*(200*p*L) by ring]
    omega
  have first : 20*(2*(h+1)*p^2) ≤ n*L := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 400*p)
    calc
      _ = 16000*(h+1)*p^3 := by ring
      _ ≤ n^2 := b
      _ ≤ n*(400*p*L) := by rw [sq];exact Nat.mul_le_mul_left _ short
      _ = n*L*(400*p) := by ring
  have second : 20*(5*(p*(L+(h+1)))) ≤ n := calc
    _ ≤ 20*(5*(p*(L+L))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ = 200*p*L := by ring
    _ ≤ n := floor
  have tail := Nat.mul_le_mul_right L second
  rw [mul_assoc 20] at tail
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
  rw [mul_assoc]
  omega

end OnlineReachabilityPreservers.ShortFull
