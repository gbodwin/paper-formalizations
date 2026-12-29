import Spanning.StageLoop

namespace Spanning.Stage
open Multi Color Scan GeneralRead Finset
variable {n r : ℕ} {I : Input n} {m : Mode} {hn : 2 ≤ n} {z : Seeds I m r}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d s t : K}

def runtime (n : ℕ) (d δ s t : K) :=
  (setupFee n:K)+9+((Nat.clog 2 n:K)+1)*(charge n (rounds n) t (oneLimit n (rounds n) d δ s)+14)

theorem loop_steps (hn : 2 ≤ n) (z : Seeds I m r) :
    (loop I hn m r z).steps ≤ setupFee n+9+∑ i, ((task I hn m r z i).steps+14) := by
  unfold loop
  dsimp only
  split
  · rw [(setup_ok I hn m).2]
    exact Nat.le_add_right ..
  · rw [(setup_ok I hn m).2]

theorem loop_time (sp : 0 ≤ s) (root : s^2 = d) (avg : (volume I.graph:K) = n*d)
    (rt : (r:K) ≤ t) (ok : Success I hn m r z) :
    ((loop I hn m r z).steps:K) ≤ runtime n d (cutoff I hn m) s t := by
  obtain ⟨T,a,x,v⟩ := certificates ok
  have dp : (0:K) < cutoff I hn m := Nat.cast_pos.mpr (delta_range I.graph hn m).1
  have dn : 0 ≤ d := root ▸ sq_nonneg s
  have tp := (Nat.cast_nonneg r).trans rt
  let c := charge n (rounds n) t (oneLimit n (rounds n) d (cutoff I hn m) s)
  have cp : 0 ≤ c := charge_nonnegative _ _ dn sp dp tp
  have sz : (Fintype.card (Indices I m):K) ≤ (Nat.clog 2 n:K)+1 := by
    exact_mod_cast axis_count I.graph (base m n)
  apply (Nat.cast_le.mpr (loop_steps hn z)).trans
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_add,Nat.cast_ofNat,runtime]
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right sz (show 0 ≤ c+14 by positivity))
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [Nat.cast_add,Nat.cast_ofNat]
  apply add_le_add _ le_rfl
  obtain ⟨u,b⟩ := (v i).2.2.2.2.2
  have scale : (cutoff I hn m:K) ≤ 2*(levelAt I m i:K) := by
    exact_mod_cast lower (cutoff_threshold I.graph hn (base m n)) i
  exact (Nat.cast_le.mpr b).trans (charged_scale hn (scale_pos hn i) (rounds_pos hn)
    dp scale sp root avg u rt)

end Spanning.Stage
