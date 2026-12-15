import OnlineReachabilityPreservers.ZoneDuneScale

/-! Track the guaranteed mass through the loss of crossings and a quadratic trim to the path budget. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}

theorem transfer {d e a b : ℕ} (pos : 0 < M) (upper : K ≤ M)
    (lost : K ≤ T + d + e) (debit : 31*M*d ≤ 2*K^2) (charge : 1000*e ≤ M)
    (initial : a*M ≤ 1000*K) (fit : a ≤ 1000)
    (score : 31000*(b+1) + 2*a^2 ≤ 31000*a) : b*M ≤ 1000*T := by
  have mono : 31000*(a*M)*M + 2*(1000*K)^2 ≤
      31000*(1000*K)*M + 2*(a*M)^2 := by
    have plus : 2*(1000*K+a*M) ≤ 31000*M := by
      have := Nat.mul_le_mul_right M fit
      omega
    obtain ⟨δ,eq⟩ := Nat.exists_eq_add_of_le initial
    rw [eq] at plus ⊢
    nlinarith only [Nat.mul_le_mul_left δ plus]
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [mono, Nat.mul_le_mul_right (M^2) score,
    Nat.mul_le_mul_right M lost,debit,Nat.mul_le_mul_right M charge]

def Paid (n s M T : ℕ) :=
  464*M ≤ 1000*T ∧ (3*n ≤ 5*s → 514*M ≤ 1000*T) ∧
  (17*n ≤ 20*s → 535*M ≤ 1000*T)

theorem paid {d e : ℕ} (pos : 0 < M) (upper : K ≤ M) (initial : Share n s M K)
    (lost : K ≤ T + d + e) (debit : 31*M*d ≤ 2*K^2) (charge : 1000*e ≤ M) :
    Paid n s M T :=
  ⟨transfer pos upper lost debit charge initial.1 (by decide) (by decide),
    fun h => transfer pos upper lost debit charge (initial.2.1 h) (by decide) (by decide),
    fun h => transfer pos upper lost debit charge (initial.2.2 h) (by decide) (by decide)⟩

end OnlineReachabilityPreservers.Detour.Dune
