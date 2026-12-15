import OnlineReachabilityPreservers.LarchDegree

/-! The exact product recurrence, extracted from the mixed balance identity on equal-size edges. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Larch
open Finset
variable {V : Type*} [DecidableEq V] {A : Finset V} {F : Finset (Finset V)}
variable {d q : ℕ}

omit [DecidableEq V] in
theorem uniform {S : Finset (Finset V)} (h : ∀ e ∈ S, w e = q) :
    score S = rate q S.card := by
  unfold score rate
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← prod_const]
  exact prod_congr rfl (fun e m => by rw [h e m])

theorem rate_succ (q d : ℕ) :
    rate q (d+1) = ((d+1 : ℝ)*q / ((d+1 : ℝ)*q+1)) * rate q d := by
  let e (i : ℕ) := ({i} : Finset ℕ) ×ˢ range (q+1)
  have inj : Function.Injective e := by
    intro i j same
    have m : (i,0) ∈ e i := by simp [e]
    rw [same] at m
    symm; simpa [e] using m
  let S := (range (d+1)).image e
  have card : S.card = d+1 := by simp [S,card_image_of_injective _ inj]
  have good (s) (m : s ∈ S) : w s = q := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    simp [w,e]
  have eq : score S = rate q (d+1) := (uniform good).trans (by rw [card])
  have ch (s) (m : s ∈ S) : (w s : ℝ) * fee S s = q * (rate q d - rate q (d+1)) := by
    have h := single m
    rw [eq, uniform (q := q) (fun i hi => good i (mem_of_mem_erase hi)),
        card_erase_of_mem m,card,Nat.succ_sub_one] at h
    rw [good s m]
    congr 1
    linarith
  have h := balance S
  have ne : S ≠ ∅ := card_pos.mp (by omega : 0 < S.card) |>.ne_empty
  rw [eq, sum_congr rfl ch, sum_const,nsmul_eq_mul,card,Nat.cast_add,Nat.cast_one] at h
  simp only [ne, ↓reduceIte,zero_add] at h
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linarith

theorem rate_zero (q : ℕ) : rate q 0 = 1 := by simp [rate]

theorem four : 4 ≤ 7 * rate 3 3 := by norm_num [rate_succ, rate_zero]

theorem six : 4 ≤ 7 * rate 5 10 := by norm_num [rate_succ, rate_zero]

end OnlineReachabilityPreservers.Larch
