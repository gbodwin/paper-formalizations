import Outer.Chains
namespace Directed.Outer
open Ram Weighted Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
def cloneCost (n r d b : ℕ) :=
  layer n 48 + (1+cellFee n)*d + layer r (16+lookup n) + b + selectFee n r
def cloneFee (h : ℕ) :=
  cloneCost h h (squareFee h (distFee h+3)) (squareFee h (cellFee h+4)) + chainFee h

def clones (c w : V → ℚ) (C : ℕ) : Batch (Finset V) :=
  let n := Fintype.card V
  let B := bill c w
  let L := univ.filter fun x => 2*B < c x
  let m := copies c B (∑ i, w i)
  letI := copyOrder m
  let d := shortcuts G L
  letI : DecidableRel (parallel (bit d.1) m) := fun x y => inferInstanceAs (Decidable (bit d.1 x.1 y.1))
  let b := board (parallel (bit d.1) m) (cellFee n+4)
  (chains (bit b.1) (fun x => boosted w L x.1) C).pull
    (cloneCost n (Fintype.card (Copies m)) d.2 b.2) (fun Y => decode m Y \ L)

theorem clones_ok {c w : V → ℚ} (C : ℕ) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (hb : 0 < bill c w) (hwc : ∑ i, w i ≤ (Fintype.card V:ℚ))
    {h : ℕ} (cap : Directed.budget (Fintype.card V) ≤ h) :
    Refines (clones G c w C) (dup G c w C) (cloneFee h) := by
  let n := Fintype.card V
  let L := univ.filter fun x => 2*bill c w < c x
  let m := copies c (bill c w) (∑ i, w i)
  let _ := copyOrder m
  let d := shortcuts G L
  let _ : DecidableRel (parallel (bit d.1) m) := fun x y => inferInstanceAs (Decidable (bit d.1 x.1 y.1))
  let b := board (parallel (bit d.1) m) (cellFee n+4)
  let _ := dupDec G L m
  have lo : n ≤ h := (budget_low n).trans cap
  have sz : 2*Fintype.card (Copies m) ≤ h :=
    (Nat.mul_le_mul_left 2 (copy_count hc hb (sum_nonneg (fun i _ => hw i)) hwc)).trans cap
  have sz' : Fintype.card (Copies m) ≤ h := by omega
  have x := shortcuts_spec G L
  have y := board_spec (parallel (bit d.1) m) (cellFee n+4)
  have eq : bit b.1 = parallel (close G L) m := y.1.trans (congrArg (fun H => parallel H m) x.1)
  have nn : ∀ i : Copies m, 0 ≤ boosted w L i.1 := by
    intro i
    unfold boosted
    split
    · exact le_rfl
    exact mul_nonneg (by norm_num) (hw i.1)
  have a := chains_ok (bit b.1) C nn sz
  rw [same (fun H [DecidableRel H] => unit H (fun i : Copies m => boosted w L i.1) C) eq] at a
  have D : d.2 ≤ squareFee h (distFee h+3) := x.2.1.trans (by
    change squareFee n (distFee n+3) ≤ _
    unfold squareFee distFee layerFee; gcongr)
  have B : b.2 ≤ squareFee h (cellFee h+4) := y.2.1.trans (by
    unfold squareFee cellFee; gcongr)
  unfold clones dup cloneFee
  apply Refines.pull a
  change cloneCost n (Fintype.card (Copies m)) d.2 b.2 ≤ _
  unfold cloneCost layer indexFee selectFee sweep lookup cellFee
  gcongr
  exact B
end Directed.Outer
