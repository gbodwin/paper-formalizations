import Outer.Account
namespace Directed.Outer
open Ram Weighted Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]

def serialStep (n : ℕ) := 20 + lookup n + cellFee n
def chainFee (h : ℕ) := layer h 36 + (indexFee h + squareFee h (serialStep h) + selectFee h h + 20)

def chains (w : V → ℚ) (C : ℕ) : Batch (Finset V) :=
  let n := Fintype.card V
  Batch.add (if ∑ i, w i < 1 then .pure ∅
    else if (n:ℚ) ≤ ∑ i, w i then .pure univ
    else
      let k := (∑ i, w i)/(n:ℚ)
      let m := fun x => ⌊w x/k⌋₊+1
      let q := Fintype.card (Copies m)
      letI := copyOrder m
      letI := serialDec G m
      let d := board (series G m) (serialStep n)
      (Batch.mk (uniform (bit d.1) k C) 0).pull
        (indexFee q+d.2+selectFee n q+20) (fun Y => Y.image Sigma.fst))
    (layer n 36)

omit [LinearOrder V] in
theorem size {w : V → ℚ} (nn : ∀ x, 0 ≤ w x)
    (a : ¬ ∑ i, w i < 1) (b : ¬ (Fintype.card V:ℚ) ≤ ∑ i, w i) :
    let k := (∑ i, w i)/(Fintype.card V:ℚ)
    Fintype.card (Copies fun x => ⌊w x/k⌋₊+1) ≤ 2*Fintype.card V := by
  intro k
  have pos : 0 < ∑ i, w i := by linarith
  have p : 0 < (Fintype.card V:ℚ) := by linarith
  have u : 0 < k := div_pos pos p
  have z : (Fintype.card V:ℚ) * k = ∑ i, w i := mul_div_cancel₀ _ p.ne'
  rw [copies_size]
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast
  apply le_of_mul_le_mul_right _ u
  rw [sum_mul]
  calc
    _ ≤ ∑ x, (w x + k) := sum_le_sum (fun x _ => by
      rw [add_mul,one_mul]
      exact add_le_add_left ((le_div_iff₀ u).mp (Nat.floor_le (div_nonneg (nn x) u.le))) _)
    _ = _ := by rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←z]; ring

theorem chains_ok {w : V → ℚ} (C : ℕ) (nn : ∀ x, 0 ≤ w x)
    {h : ℕ} (cap : 2*Fintype.card V ≤ h) :
    Refines (chains G w C) (unit G w C) (chainFee h) := by
  let n := Fintype.card V
  have low : n ≤ h := by unfold n; omega
  have l : layer n 36 ≤ layer h 36 := by unfold layer indexFee sweep; gcongr
  unfold chains unit chainFee
  dsimp only
  split
  · exact Refines.add (b:=Batch.pure _) ⟨rfl,Nat.zero_le _⟩ l
  next a =>
    split
    · exact Refines.add (b:=Batch.pure _) ⟨rfl,Nat.zero_le _⟩ l
    next b =>
      let k := (∑ i, w i)/(n:ℚ)
      let m := fun x => ⌊w x/k⌋₊+1
      let _ := copyOrder m
      let _ := serialDec G m
      have sz : Fintype.card (Copies m) ≤ h := (size nn a b).trans cap
      have d := board_spec (series G m) (serialStep n)
      apply Refines.add _ l
      constructor
      · have e := same (fun H [DecidableRel H] => uniform H k C) d.1
        exact congrArg (fun p : Plan (Finset (Copies m)) => p.map (fun Y => Y.image Sigma.fst)) e
      · dsimp only [Batch.pull,Nat.add_zero]
        have q := d.2.1
        have t : squareFee (Fintype.card (Copies m)) (serialStep n) ≤ squareFee h (serialStep h) := by
          unfold squareFee serialStep cellFee lookup; gcongr
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
          (by unfold indexFee sweep; gcongr) (q.trans t)) (by unfold selectFee sweep; gcongr)) _
end Directed.Outer
