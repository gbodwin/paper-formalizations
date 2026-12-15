import OnlineReachabilityPreservers.ZoneFrostOutput

/-! Choose a dyadic parameter just above a root of the binary logarithm. The power loss has no iterated logarithm. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open Detour RowBand Comparison Finset
open TerminalSequence (depth)
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p a g T R M : ℕ} {rows : Family n p}
def E (a : ℕ) := 2^depth a
def Bound (a g R p B : ℕ) : Prop :=
  B^E a ≤ (18*loss a g 2 R)^E a * (Nat.log 2 p)^(E a-1)

theorem choose_scale (a g R : ℕ) (hp : 2 ≤ p) :
    ∃ T : ℕ, 0 < T ∧ p < 2^(T^E a) ∧ Bound a g R p (18*loss a g T R) := by
  let H := Nat.log 2 p
  let j := Nat.log 2 H / E a
  have e : 0 < E a := Nat.two_pow_pos _
  have cap : j*E a ≤ Nat.log 2 H := Nat.div_mul_le_self ..
  have up : H < (2^(j+1))^E a := by
    rw [← pow_mul,mul_comm]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ (Nat.log 2 H) e))
  refine ⟨2^(j+1),by positivity,?_,?_⟩
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).trans_le (Nat.pow_le_pow_right (by decide) up)
  have hpos : 0 < H := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hp : 2^1 ≤ p)
  have low : 2^(j*E a) ≤ H := Nat.pow_le_of_le_log hpos.ne' cap
  have eq : loss a g (2^(j+1)) R = loss a g 2 R * (2^j)^(E a-1) := by
    unfold loss power E
    rw [pow_succ,mul_pow]
    ring
  rw [Bound,eq,← mul_assoc,mul_pow,pow_right_comm (2^j)]
  rw [pow_mul] at low
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)

theorem height_le (a g n p M : ℕ) : heightRatio a g n p M ≤ p :=
  Nat.div_le_self ..

end OnlineReachabilityPreservers.RankMesh
