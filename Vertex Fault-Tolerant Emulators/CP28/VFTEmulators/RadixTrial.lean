import VFTEmulators.OnlineBudget
namespace VFTEmulators.Stream
open Finset
noncomputable section
variable {d n : ℕ}

def horner (d : ℕ) : (n : ℕ) → (Fin n → Fin d) → ℕ × ℕ
  | 0,_ => (0,1)
  | n+1,f =>
    let a := horner d n (fun i => f i.succ)
    ((f 0).val + d*a.1,a.2+5)

theorem digit_loop (f : Fin n → Fin d) :
    horner d n f = ((finFunctionFinEquiv f).val,1+5*n) := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih]
    simp only [finFunctionFinEquiv_apply]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    simp [← mul_assoc,mul_comm d,Nat.mul_succ,add_assoc]
    rw [sum_mul]

def rangeSize (d : ℕ) := 2^Nat.clog 2 d

theorem radix_bound (hd : 0 < d) :
    d ≤ rangeSize d ∧ rangeSize d ≤ 2*d ∧ Nat.clog 2 d ≤ d := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_,Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le⟩
  unfold rangeSize
  by_cases big : 1 < d
  · have pos := Nat.clog_pos (by decide : 1 < 2) big
    have lt := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) big
    rw [show 2^Nat.clog 2 d = 2*2^(Nat.clog 2 d-1) by rw [← pow_succ',Nat.sub_add_cancel pos]]
    exact Nat.mul_le_mul_left _ lt.le
  rw [show d = 1 by omega];decide

abbrev Supply (d n : ℕ) := Fin n → Fin (rangeSize d)

def attempt (d : ℕ) : (n : ℕ) → Supply d n → Option (Fin d) × ℕ
  | 0,_ => (none,0)
  | n+1,x =>
    if h : (x 0).val < d then (some ⟨_,h⟩,1)
    else
      let a := attempt d n (fun j => x j.succ)
      (a.1,1+a.2)

theorem split_trials (F : Supply d (n+1) → ℕ) :
    (∑ x, F x) = ∑ a : Fin (rangeSize d), ∑ y : Supply d n, F (Fin.cons a y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin (rangeSize d))),Fintype.sum_prod_type]
  rfl

def tally (d n : ℕ) (q : Option (Fin d)) :=
  ∑ x : Supply d n, if (attempt d n x).1 = q then 1 else 0

theorem radix_sum (hd : 0 < d) (n : ℕ) (q : Option (Fin d)) :
    tally d (n+1) q = (if q = none then 0 else rangeSize d ^ n) +
      (rangeSize d - d)*tally d n q := by
  let L := rangeSize d
  let Y := univ.filter (fun a : Fin L => a.val < d)
  let N := univ.filter (fun a : Fin L => ¬ a.val < d)
  have h := (radix_bound hd).1
  have cnt : Y.card = d := by
    rw [← card_fin d]
    exact card_bij (fun i m => (⟨i.val,(mem_filter.mp m).2⟩ : Fin d)) (fun _ _ => mem_univ _)
      (fun _ _ _ _ e => Fin.ext (congrArg (Fin.val (n := d)) e))
      (fun i _ => ⟨⟨i.val,i.isLt.trans_le h⟩,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩)
  have neg : N.card = L-d := by
    have z : Y.card+N.card = L := (card_filter_add_card_filter_not ..).trans (card_fin _)
    omega
  rw [tally,split_trials,← sum_filter_add_sum_filter_not _ (fun a => a.val < d)]
  congr 1
  · cases q with
    | none =>
      apply sum_eq_zero
      intro a m
      simp [attempt,(mem_filter.mp m).2]
    | some q =>
      let u : Fin L := ⟨q.val,q.isLt.trans_le h⟩
      rw [sum_eq_single u]
      · simp [attempt,u,q.isLt,Supply]
      · intro a m ne
        have diff : a.val ≠ q.val := fun e => ne (Fin.ext e)
        simp [attempt,(mem_filter.mp m).2,Fin.ext_iff,diff]
      · exact fun out => (out (mem_filter.mpr ⟨mem_univ _,q.isLt⟩)).elim
  have v : ∀ a ∈ N, (∑ y : Supply d n,
      if (attempt d (n+1) (Fin.cons a y)).1 = q then 1 else 0) = tally d n q := by
    intro a m
    simp [attempt,(mem_filter.mp m).2,tally]
  exact (sum_congr (s₁ := N) rfl v).trans (by rw [sum_const,smul_eq_mul,neg])

theorem digit_distribution (hd : 0 < d) (n : ℕ) :
    tally d n none = (rangeSize d - d)^n ∧
    (∀ q : Fin d, d * tally d n (some q) + tally d n none = rangeSize d ^ n) := by
  induction n with
  | zero => simp [tally,attempt,Supply]
  | succ n ih =>
    rw [radix_sum hd]
    simp only [ite_true,zero_add]
    refine ⟨by rw [ih.1,pow_succ'],?_⟩
    intro q
    rw [radix_sum hd]
    simp only [reduceCtorEq,ite_false]
    have h := Nat.sub_add_cancel (radix_bound hd).1
    calc
      _ = d*rangeSize d^n+(rangeSize d-d)*(d*tally d n (some q)+tally d n none) := by ring
      _ = _ := by rw [ih.2,← add_mul,add_comm d,h,pow_succ']
end
end VFTEmulators.Stream
