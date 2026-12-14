import OnlineReachabilityPreservers.WidePathHeavyComplete
import OnlineReachabilityPreservers.LiftedBoxPower

/-! The dimension-three lifted construction at the upper endpoint.
Its score exceeds the initial Theorem 43 ceiling by 25s bits up to a constant. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Above
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n s : ℕ}

theorem seed (positive : 3 ≤ s) (low : 2^(400*s) ≤ n) (up : n ≤ 2^(400*s+401)) (k : ℕ) :
    ∃ rows : Rows n (2^(532*s)), Valid k rows ∧ 2^(559*s) ≤ 8*mass rows := by
  let p := 2^(532*s)
  let M := 2^(559*s)
  have tall : 8*n ≤ M := by
    apply (Nat.mul_le_mul_left 8 up).trans
    rw [show (8:ℕ)=2^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have wide : 8*p ≤ M := by
    unfold p M
    rw [show (8:ℕ)=2^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have vol : LiftedPowerRange n p M := by
    refine ⟨3,by decide,?_⟩
    change M^20 ≤ 2^20*n^8*p^15
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 8)))
    unfold M p
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨v,hv,q,hq,rows,_,nd,free,large,_,_⟩ :=
    exists_frozen_full_all_of_lifted_power_range ((by positivity : 0 < 2^(400*s)).trans_le low)
      (show 0<p by unfold p;positivity) tall wide vol
  obtain ⟨out,ss,legal,eq⟩ := exists_disjoint_copies_with_budgets (t:=1) (half:=false) (k:=k)
    rows (fun i => (nd i).2) (fun d _ => free d)
    (by simpa using hv : 1*v ≤ n) (by simpa using hq : 1*q ≤ p)
  rw [one_mul] at eq
  exact ⟨out,⟨ss,legal⟩,by unfold mass;rw [eq];exact large⟩

end OnlineReachabilityPreservers.Above
