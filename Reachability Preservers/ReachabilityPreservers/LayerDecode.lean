import ReachabilityPreservers.LayerScale

namespace ReachabilityPreservers.Network.Layer
open Finset Rounding
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}

/-- Generalize the earlier conversion proof to a supplied common denominator. -/
theorem from_scale {x : Table V} {M : ℕ} {w : Var V → ℕ}
    (h : Valid G Q d x) (p : 0 < M)
    (k : ∀ i ∈ vars G Q d, (w i:ℚ) = M*x i) :
    (construct G M w).Feasible G Q d ∧ ((construct G M w).cost G:ℚ) = M*objective G x := by
  let y := construct G M w
  change y.Feasible G Q d ∧ (y.cost G:ℚ) = M*objective G x
  have cap (e) (m : e ∈ G) : (y.cap e:ℚ) = M*x (.cap e) := k _ (cap_mem Q d m)
  have val (q) (m : q ∈ Q) : (y.value q:ℚ) = M*x (.val q) := k _ (val_mem G d m)
  have f (q) (m : q ∈ Q) (i) (l : i < d) (e) :
      (y.flux q i e:ℚ) = M*flow G x q i e := by
    by_cases b : e.1 = e.2 ∨ e ∈ G
    · simp only [y,construct,flow,b,↓reduceIte,k _ (arc_mem G m l e)]
    simp [y,construct,flow,b]
  have pos (q) (m : q ∈ Q) (i) (l : i ≤ d) (u) : (y.pos q i u:ℚ) = M*outgoing G d x q i u := by
    have eq := sub_eq_zero.mp (h.eq (q,i,u) (mem_product.mpr
      ⟨m,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),mem_univ _⟩⟩))
    change incoming G x q i u = outgoing G d x q i u at eq
    rw [← eq]
    cases i with
    | zero =>
      change ((point q.1 (y.value q) u:ℕ):ℚ) = _
      simp [point,incoming,mul_ite,val q m]
    | succ i =>
      change ((∑ v, y.flux q i (v,u) : ℕ):ℚ) = _
      simp only [incoming,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.cast_sum,mul_sum]
      exact sum_congr rfl fun _ _ => f q m i l _
  refine ⟨⟨p,?_,?_⟩,?_⟩
  · have g := mul_le_mul_of_nonneg_left (sub_nonneg.mp h.target) (Nat.cast_nonneg (α := ℚ) M)
    have e : (Q.card:ℚ)*M ≤ 2*∑ q ∈ Q, (y.value q:ℚ) := by
      rw [sum_congr rfl val,← mul_sum]
      linarith
    change Q.card*M ≤ 2*∑ q ∈ Q, y.value q
    exact_mod_cast e
  · intro q m
    refine ⟨?_,rfl,?_,?_,?_⟩
    · have b : (y.value q:ℚ) ≤ M := (val q m).le.trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_nonneg.mp (h.unit q m)))
      exact Nat.cast_le.mp b
    · funext u
      apply Nat.cast_injective (R := ℚ)
      rw [pos q m d le_rfl]
      simp [outgoing,point,mul_ite,val q m]
    · intro i l
      refine ⟨?_,fun _ => rfl,?_⟩
      · intro u
        apply Nat.cast_injective (R := ℚ)
        rw [pos q m i l.le,Nat.cast_sum]
        simp only [outgoing,l.ne,↓reduceIte,mul_sum]
        exact sum_congr rfl fun _ _ => f q m i l _
      intro u v z
      by_contra b
      simp [y,construct,b] at z
    intro e m' ne
    apply Nat.cast_le (α := ℚ) |>.mp
    rw [cap e m',Nat.cast_sum,sum_congr rfl (fun i hi => f q m i (mem_range.mp hi) e),← mul_sum]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (h.paid (q,e)
      (mem_product.mpr ⟨m,mem_filter.mpr ⟨m',ne⟩⟩))) (Nat.cast_nonneg _)
  rw [objective,LP.cost,Nat.cast_sum,mul_sum]
  exact sum_congr rfl cap

end ReachabilityPreservers.Network.Layer
