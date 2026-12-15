import OnlineReachabilityPreservers.CedarModels
-- Keep the prior attribution of the shared Box.price equation in the declaration inventory.
import OnlineReachabilityPreservers.DimensionExample
import OnlineReachabilityPreservers.ZAspectOutput

/-! A uniform lower envelope for the indexed full-four maximum at arbitrary positive budgets. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
open Comparison Real
variable {n p B x y q : ℕ}

theorem root {r a : ℕ} (pr : 0 < r) (pa : 0 < a) :
    ∃ q, Nat.Prime q ∧ 2 < q ∧ a ≤ q^r ∧ q^r ≤ 3^r*a := by
  obtain ⟨q,pq,lo,hi⟩ := prime_above_root pr pa
  by_cases large : 2 < q
  · exact ⟨q,pq,large,lo,hi.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))⟩
  exact ⟨3,by decide,by decide,lo.trans (Nat.pow_le_pow_left (by omega) _),Nat.le_mul_of_pos_right _ pa⟩

theorem cover (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B)
    {l d : ℕ} (model : Grid x y l d) (wide : n ≤ x) (deep : p ≤ y)
    (room : x = l*q^7) : n*p ≤ 4*q^7*B := by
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
    ∃ q, 0 < q ∧ max n p ≤ q^10 ∧ min n p ≤ q^8 ∧ n*p ≤ 4*q^7*B ∧
      (q^10 ≤ 3^10*max n p ∨ q^8 ≤ 3^8*min n p) := by
  obtain ⟨u,pu,ou,lu,hu⟩ := root (by decide : 0 < 10) (hn.trans_le (le_max_left n p))
  obtain ⟨v,pv,ov,lv,hv⟩ := root (by decide : 0 < 8) (lt_min hn hp)
  let q := max u v
  have hi : max n p ≤ q^10 := lu.trans (Nat.pow_le_pow_left (le_max_left ..) _)
  have lo : min n p ≤ q^8 := lv.trans (Nat.pow_le_pow_left (le_max_right ..) _)
  have odd : 2 < q := ou.trans_le (le_max_left ..)
  have prime : q.Prime := (show q = u ∨ q = v from max_choice u v).elim (fun h => h.symm ▸ pu) (fun h => h.symm ▸ pv)
  refine ⟨q,prime.pos,hi,lo,?_,?_⟩
  · obtain ⟨left,right⟩ := models q prime odd
    rcases le_total n p with e|e
    · rw [max_eq_right e] at hi
      rw [min_eq_left e] at lo
      exact cover hn hp full right lo hi (by ring)
    rw [max_eq_left e] at hi
    rw [min_eq_right e] at lo
    exact cover hn hp full left hi lo (by ring)
  rcases (show q = u ∨ q = v from max_choice ..) with e|e
  · exact .inl (e.symm ▸ hu)
  exact .inr (e.symm ▸ hv)

noncomputable def floorLog (X Y : ℝ) := min (3/10*X + Y) (X + Y/8)

theorem floor_bound (hn : 0 < n) (hp : 0 < p) (full : FullMaximum n p 4 B) :
    floorLog (log (max (n:ℝ) p)) (log (min (n:ℝ) p)) ≤ log (7077888*(B:ℝ)) := by
  obtain ⟨q,hq,_,_,size,high⟩ := select hn hp full
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have b0 : 0 < (B:ℝ) := by exact_mod_cast (hn.trans_le ((le_max_left ..).trans (full.dense hn hp)))
  have bound := log_le_log (mul_pos n0 p0)
    (show (n:ℝ)*p ≤ 4*q^7*(B:ℝ) by exact_mod_cast size)
  have c := log_le_log (show (0:ℝ)<4*3^7 by norm_num) (show (4:ℝ)*3^7 ≤ 7077888 by norm_num)
  rw [log_mul n0.ne' p0.ne',log_mul (by positivity) b0.ne',log_mul (by norm_num) (by positivity),log_pow] at bound
  rw [log_mul (by norm_num) (by norm_num),log_pow] at c
  rw [log_mul (by norm_num) b0.ne',floorLog]
  have s : log (max (n:ℝ) p) + log (min (n:ℝ) p) = log n + log p := by
    rcases le_total (n:ℝ) p with h|h
    · rw [max_eq_right h,min_eq_left h,add_comm]
    rw [max_eq_left h,min_eq_right h]
  rcases high with h|h
  · have d := log_le_log (by positivity : 0 < (q:ℝ)^10)
      (show (q:ℝ)^10 ≤ 3^10*max (n:ℝ) p by exact_mod_cast h)
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at d
    apply min_le_of_left_le
    push_cast at *
    linarith only [s,d,c,bound]
  have d := log_le_log (by positivity : 0 < (q:ℝ)^8)
    (show (q:ℝ)^8 ≤ 3^8*min (n:ℝ) p by exact_mod_cast h)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at d
  apply min_le_of_right_le
  push_cast at *
  linarith only [s,d,c,bound]

end OnlineReachabilityPreservers.Cedar
