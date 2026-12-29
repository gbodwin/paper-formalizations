import VFTEmulators.RadixTrial
namespace VFTEmulators.Stream
open Finset
noncomputable section
variable {d n : ℕ}

theorem digit_failure (hd : 0 < d) (n : ℕ) :
    2^n * tally d n none ≤ Fintype.card (Supply d n) := by
  rw [(digit_distribution hd n).1,← mul_pow]
  have h := radix_bound hd
  simpa [Supply] using (Nat.pow_le_pow_left (show 2*(rangeSize d-d) ≤ rangeSize d by omega) n)

def reads (d n : ℕ) := ∑ x : Supply d n, (attempt d n x).2

theorem digit_mean (hd : 0 < d) (n : ℕ) :
    reads d n ≤ 2*Fintype.card (Supply d n) := by
  let L := rangeSize d
  have rad := radix_bound hd
  have size (n : ℕ) : Fintype.card (Supply d n) = L^n := by simp [Supply,L]
  let N := (univ : Finset (Fin L)).filter fun a => ¬ a.val < d
  have neg : 2*N.card ≤ L := by
    let Y := (univ : Finset (Fin L)).filter fun a => a.val < d
    have cnt : Y.card = d := by
      rw [← card_fin d]
      exact card_bij (fun i m => (⟨i.val,(mem_filter.mp m).2⟩ : Fin d)) (fun _ _ => mem_univ _)
        (fun _ _ _ _ e => Fin.ext (congrArg (Fin.val (n := d)) e))
        (fun i _ => ⟨⟨i.val,i.isLt.trans_le rad.1⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩)
    have z : Y.card+N.card = L := (card_filter_add_card_filter_not ..).trans (card_fin _)
    change _ ∧ L ≤ 2*d ∧ _ at rad
    omega
  induction n with
  | zero => simp [reads,attempt]
  | succ n ih =>
    rw [reads,split_trials,size,pow_succ']
    have cost (a : Fin L) :
        (∑ y : Supply d n, (attempt d (n+1) (Fin.cons a y)).2) =
          L^n + if ¬ a.val < d then reads d n else 0 := by
      by_cases ok : a.val < d
      · simp only [attempt,Fin.cons_zero,dite_eq_left ok,ite_eq_right (not_not.mpr ok),
          add_zero,sum_const,card_univ,smul_eq_mul,mul_one,size]
      simp only [attempt,Fin.cons_zero,dite_eq_right ok,Fin.cons_succ,ite_eq_left ok,
        sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,size,reads]
    simp_rw [cost]
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_univ,Fintype.card_fin]
    rw [size] at ih
    have z : N.card * reads d n ≤ L*L^n :=
      (Nat.mul_le_mul_left N.card ih).trans
        (by rw [← mul_assoc,mul_comm N.card];exact Nat.mul_le_mul_right _ neg)
    change L*L^n+N.card*reads d n ≤ 2*(L*L^n)
    omega
end
end VFTEmulators.Stream
