import OnlineReachabilityPreservers.WideIntervals

/-! Control the seventh-power score by the number of complete dyadic intervals. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Wide
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k X M q v : ℕ}

theorem halve_rows (many : 64 ≤ q) (rows : Fin q → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (ok : BridgeFree (Before rows) k) :
    ∃ part : Fin (q/2) → List (Fin n), (∀ i, (part i).Nodup) ∧ BridgeFree (Before part) k ∧
      32*(∑ i, (rows i).length) ≤ 65*(∑ i, (part i).length) := by
  obtain ⟨S,sub,fit,high⟩ := trim_weights_ratio (univ : Finset (Fin q))
    (fun i => (rows i).length) (by decide : 32 ≤ 65)
    (by simp; omega : 32*(univ : Finset (Fin q)).card ≤ 65*(q/2))
  obtain ⟨T,inc,_,size⟩ := exists_subsuperset_card_eq sub fit (by simp; omega)
  let e := T.orderEmbOfFin size
  refine ⟨rows ∘ e,fun i => ss _,?_,?_⟩
  · intro j hj
    exact ⟨fun b => (ok hj).false (b.mapPaths e e.injective (fun _ _ _ h => h))⟩
  · have total := high.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset inc))
    conv_rhs at total => rw [← T.map_orderEmbOfFin_univ size, sum_map]
    exact total

theorem step_estimate {H B C : ℕ} (cp : 0 < C) (qp : 0 < q)
    (ratio : 32*H ≤ 65*B) (prior : B^7 ≤ C*(q/2)^2) :
    H^7 < (C*2^6)*q^2 := by
  apply (mul_lt_mul_iff_right₀ (show 0 < (32:ℕ)^7*4 by positivity)).mp
  calc
    _ = (32*H)^7*4 := by ring
    _ ≤ (65*B)^7*4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ratio _)
    _ ≤ 65^7*(C*(q/2)^2)*4 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ prior)
    _ = 65^7*(C*(2*(q/2))^2) := by ring
    _ ≤ 65^7*(C*q^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ < (32^7*4*2^6)*(C*q^2) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by ring


theorem growth (three : 3 ≤ k) (hp : 0 < p) (fit : 4*p ≤ n)
    (large : 64*n ≤ X) (seed : Fin p → List (Fin n)) (simple : ∀ i, (seed i).Nodup)
    (legal : BridgeFree (Before seed) k) (rich : 8*(n+p) < ∑ i, (seed i).length) :
    (∑ i, (seed i).length)^7 ≤ 1024*n^2*X^4*2^(6*(scales n (4*p) k X).card)*p^2 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    let C := 1024*n^2*X^4
    let Z := C*2^(6*(scales n (4*p) k X).card)
    have hn : 0 < n := by omega
    by_contra! big
    change Z*p^2 < _ at big
    have inc : C ≤ Z := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨q,hq,pos,good,rows,ss,ok,score⟩ := descent three hp fit (by omega) seed simple legal rich inc big.le
    have goodCopy := good
    obtain ⟨best,_,valid,free,top,mass,_⟩ := good n q le_rfl (by omega) le_rfl (by omega)
    let H := ∑ i, (best i).length
    change X ≤ H at mass
    have many : 64 ≤ q := by
      apply Nat.le_of_mul_le_mul_right _ hn
      calc
        _ ≤ H := large.trans mass
        _ ≤ ∑ _i : Fin q, n := sum_le_sum fun i _ => by
          rw [← List.toFinset_card_of_nodup (valid i).2]
          simpa using card_le_univ (best i).toFinset
        _ = q*n := by simp
    obtain ⟨part,sp,fp,ratio⟩ := halve_rows many best (fun i => (valid i).2) free
    change 32*H ≤ _ at ratio
    have prior := ih (q/2) (by omega) (by omega) (by omega) part sp fp (by omega)
    have px : 0 < X := by omega
    have step := step_estimate (C := C*2^(6*(scales n (4*(q/2)) k X).card)) (by unfold C; positivity) pos ratio prior
    have count := Wide.step hq pos goodCopy
    have bound : C*2^(6*(scales n (4*(q/2)) k X).card)*2^6 ≤ Z := by
      rw [mul_assoc,← pow_add,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 6 count))
    exact (step.trans_le (Nat.mul_le_mul_right _ bound)).not_ge
      (score.trans (Nat.pow_le_pow_left (top rows ss ok) _))

end OnlineReachabilityPreservers.Wide
