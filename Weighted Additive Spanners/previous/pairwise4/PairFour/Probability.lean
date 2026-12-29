import PairFour.Batch
open Finset
namespace WA.Exec.Demand
open Four (remaining remain_iff remain_eq)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ}
local notation "n" => Fintype.card V

theorem batch_failure (N : Network V) (hn : 0 < n) (hq : 0 < q)
    (pos : 0 < #P) (hp : #P ≤ q^7) (k : ℕ) :
    (draws (law V q) (k+1)).prob
      (fun z => batch N P q ∅ (Two.tape _ (k+1) z) = none) ≤
      1/98 + 128*(97/98:ℝ)^(k+1) := by
  let O := trial N P q
  let μ := law V q
  let ν := draws μ (k+1)
  let B := 6*n*q^2
  let big := fun R => 98*B < #(O R)
  let rest := fun z => leftOver N.real P (WA.run O B (k+1) z) (4*N.real.W)
  let fail := fun z => batch N P q ∅ (Two.tape _ (k+1) z) = none
  have hb : 0 < B := by unfold B; positivity
  have h := trial_spec N hn hq hp
  have first : μ.prob big ≤ 1/98 := by
    have m : (98*(B:ℝ)) * μ.prob big ≤ B := by
      unfold Law.prob
      rw [← μ.mul]
      apply le_trans _ h.size
      apply μ.mono
      intro z
      by_cases hz : big z
      · rw [ind_yes hz,mul_one]
        exact_mod_cast (show 98*B ≤ #(O z) from Nat.le_of_lt hz)
      rw [ind_no hz,mul_zero]
      positivity
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 98*(B:ℝ))
    linarith
  let penalty := fun z : Draw (Proposal V) (k+1) => ind (big z.1)
  have head : ν.avg penalty ≤ 1/98 :=
    ((μ.left (draws μ k) (fun R => ind (big R))).le).trans first
  have bound : ν.avg (fun z => (#(rest z):ℝ)) ≤ #P*(97/98:ℝ)^(k+1) := h.left hb (k+1)
  have point (z) : (#P:ℝ)*ind (fail z) ≤ (#P:ℝ)*penalty z + 128*(#(rest z):ℝ) := by
    have pn : 0 ≤ penalty z := ind_nn _
    by_cases e : fail z
    swap
    · rw [ind_no e,mul_zero]; positivity
    rw [ind_yes e,mul_one]
    by_cases b : big z.1
    · have eq : penalty z = 1 := ind_yes b
      rw [eq,mul_one]
      exact le_add_of_nonneg_right (by positivity)
    have bad : #P < 128*#(remaining N P (pool N P q ∅ (Two.tape _ (k+1) z))) := by
      refine fail_large e (.inr ⟨z.1,?_,Nat.le_of_not_gt b⟩)
      obtain ⟨x,xs⟩ := z
      simp [Two.tape]
    rw [pool_eq,empty_union,remain_eq (N := N) (h.run_bound (k+1) z).1] at bad
    apply le_add_of_nonneg_of_le (by positivity)
    exact_mod_cast bad.le
  have le := ν.mono point
  rw [ν.mul,ν.add,ν.mul,ν.mul] at le
  apply le_of_mul_le_mul_left _ (show 0 < (#P:ℝ) by positivity)
  apply le.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left head (by positivity))
    (mul_le_mul_of_nonneg_left bound (by positivity))).trans (by apply le_of_eq; ring)

theorem batch686 (N : Network V) (hn : 0 < n) (hq : 0 < q)
    (pos : 0 < #P) (hp : #P ≤ q^7) :
    (draws (law V q) 686).prob
      (fun z => batch N P q ∅ (Two.tape _ 686 z) = none) ≤ 1/4 := by
  apply (batch_failure N hn hq pos hp 685).trans
  have small : (97/98:ℝ)^98 ≤ 2/5 := by norm_num
  rw [show 685+1 = 98*7 by decide,pow_mul]
  have le := pow_le_pow_left₀ (by positivity) small 7
  linarith

end WA.Exec.Demand
