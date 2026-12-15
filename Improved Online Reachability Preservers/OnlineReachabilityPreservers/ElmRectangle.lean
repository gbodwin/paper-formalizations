import OnlineReachabilityPreservers.ElmModel

/-! Cover the vertex budget by choosing the prime for four times its size. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Elm
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Comparison

theorem select {n p B : ℕ} (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B) :
    ∃ q, 0 < q ∧ 4*n ≤ q^7 ∧ p ≤ q^6 ∧ n*p ≤ 4*q^5*B ∧
      (q^7 ≤ 6^7*n ∨ q^6 ≤ 6^6*p) := by
  obtain ⟨u,pu,ou,lu,hu⟩ := Cedar.root (by decide : 0 < 7) (Nat.mul_pos (by decide : 0 < 4) hn)
  obtain ⟨v,pv,ov,lv,hv⟩ := Cedar.root (by decide : 0 < 6) hp
  let q := max u v
  have hi : 4*n ≤ q^7 := lu.trans (Nat.pow_le_pow_left (le_max_left ..) _)
  have lo : p ≤ q^6 := lv.trans (Nat.pow_le_pow_left (le_max_right ..) _)
  have odd : 2 < q := ou.trans_le (le_max_left ..)
  have prime : q.Prime := (show q = u ∨ q = v from max_choice u v).elim
    (fun h => h.symm ▸ pu) (fun h => h.symm ▸ pv)
  have wide : n ≤ side q^2*q^5 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    exact hi.trans (calc
      _ = q^2*q^5 := by ring
      _ ≤ (2*side q)^2*q^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (size q) _)
      _ = _ := by ring)
  refine ⟨q,prime.pos,hi,lo,Hazel.cover (q := q) hn hp full (model q prime odd) wide lo rfl,?_⟩
  rcases (show q = u ∨ q = v from max_choice ..) with e|e
  · left
    rw [e]
    omega
  right
  rw [e]
  omega

end OnlineReachabilityPreservers.Elm
