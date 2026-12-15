import OnlineReachabilityPreservers.HazelModel

/-! Rectangular restriction to arbitrary positive budgets. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Hazel
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Comparison Real
variable {n p B x y q : ℕ}
theorem cover (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B)
    {l d : ℕ} (model : Cedar.Grid x y l d) (wide : n ≤ x) (deep : p ≤ y)
    (room : x = l*q^5) : n*p ≤ 4*q^5*B := by
  obtain ⟨rows,_,ss,ok,total,_⟩ := model
  have cut := scaled_rectangle_mass_bound (half := false) (k := 4) (a := x/n+1) (b := y/p+1)
    (Nat.succ_pos _) (Nat.succ_pos _) full.2
    ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)).le
    ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le rows (fun i => (ss i).2.1) ok
  rw [total] at cut
  have lx : 0 < l := Nat.pos_of_mul_pos_right ((hn.trans_le wide).trans_eq room)
  have cx : (x/n+1)*n ≤ 2*x := by rw [add_mul,one_mul];have := Nat.div_mul_le_self x n;omega
  have cy : (y/p+1)*p ≤ 2*y := by rw [add_mul,one_mul];have := Nat.div_mul_le_self y p;omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos lx (hp.trans_le deep))
  calc
    _ ≤ (y/p+1)*(x/n+1)*B*(n*p) := Nat.mul_le_mul_right _ cut
    _ = (x/n+1)*n*((y/p+1)*p)*B := by ring
    _ ≤ 2*x*(2*y)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul cx cy)
    _ = _ := by rw [room];ring

theorem select (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B) :
    ∃ q, 0 < q ∧ n ≤ q^6 ∧ p ≤ q^7 ∧ n*p ≤ 4*q^5*B ∧
      (q^6 ≤ 3^6*n ∨ q^7 ≤ 3^7*p) := by
  obtain ⟨u,pu,ou,lu,hu⟩ := Cedar.root (by decide : 0 < 6) hn
  obtain ⟨v,pv,ov,lv,hv⟩ := Cedar.root (by decide : 0 < 7) hp
  let q := max u v
  have hi : n ≤ q^6 := lu.trans (Nat.pow_le_pow_left (le_max_left ..) _)
  have lo : p ≤ q^7 := lv.trans (Nat.pow_le_pow_left (le_max_right ..) _)
  have odd : 2 < q := ou.trans_le (le_max_left ..)
  have prime : q.Prime := (show q = u ∨ q = v from max_choice u v).elim
    (fun h => h.symm ▸ pu) (fun h => h.symm ▸ pv)
  refine ⟨q,prime.pos,hi,lo,cover (q := q) hn hp full (model q prime odd) hi lo (by ring),?_⟩
  rcases (show q = u ∨ q = v from max_choice ..) with e|e
  · exact .inl (e.symm ▸ hu)
  exact .inr (e.symm ▸ hv)
end OnlineReachabilityPreservers.Hazel
