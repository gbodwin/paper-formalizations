import Outer.Clones
namespace Directed.Outer
open Ram Weighted Finset
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
  {h : ℕ} {c w : V → ℚ}
def scaleFee (h : ℕ) := layer h 48 + cloneFee h
def scale (c w : V → ℚ) (C : ℕ) : Batch (Finset V) :=
  let u := fun x => min (w x) 1
  Batch.add (if ∑ i, u i < 1 then .pure ∅
    else if bill c u = 0 then .pure (univ.filter fun i => 0 < u i)
    else clones G c u C) (layer (Fintype.card V) 48)

theorem scale_ok (C : ℕ) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (cap : Directed.budget (Fintype.card V) ≤ h) :
    Refines (scale G c w C) (weight G c w C) (scaleFee h) := by
  have low := (budget_low _).trans cap
  have l : layer (Fintype.card V) 48 ≤ layer h 48 := by unfold layer indexFee sweep; gcongr
  let u := fun x => min (w x) 1
  have hu : ∀ x, 0 ≤ u x := fun x => le_min (hw x) zero_le_one
  have nn : 0 ≤ bill c u := sum_nonneg (fun i _ => mul_nonneg (hc i) (hu i))
  have hi : ∑ i, u i ≤ (Fintype.card V:ℚ) :=
    (sum_le_sum (s:=univ) (fun i _ => show u i ≤ 1 from min_le_right _ _)).trans (by simp)
  unfold scale scaleFee weight
  dsimp only
  split
  · exact Refines.add (b:=Batch.pure _) ⟨rfl,Nat.zero_le _⟩ l
  split
  · exact Refines.add (b:=Batch.pure _) ⟨rfl,Nat.zero_le _⟩ l
  next b => exact (clones_ok G C hc hu (lt_of_le_of_ne nn (Ne.symm b)) hi cap).add l

def cutStep (n : ℕ) := cellFee n+lookup n+9
def vertexFee (h : ℕ) :=
  layer h 60 + (squareFee h (cutStep h) + selectFee h h + scaleFee h)
def vertices (c w : V → ℚ) (C : ℕ) : Batch (Finset V) :=
  let n := Fintype.card V
  let t : ℚ := cube n
  Batch.add (if t^2 ≤ ∑ x, w x then
    let L := univ.filter (fun x => 1/(4*t) ≤ w x)
    letI := resDec G L
    let a := board (residual G L) (cutStep n)
    (scale (bit a.1) c (boosted w L) C).pull (a.2+selectFee n n) (fun X => L ∪ X)
    else scale G c w C) (layer n 60)

theorem vertices_ok (C : ℕ) (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x)
    (cap : Directed.budget (Fintype.card V) ≤ h) :
    Refines (vertices G c w C) (vertex G c w C) (vertexFee h) := by
  let n := Fintype.card V
  have low : n ≤ h := (budget_low _).trans cap
  have l : layer n 60 ≤ layer h 60 := by unfold layer indexFee sweep; gcongr
  unfold vertices vertexFee vertex
  dsimp only
  apply Refines.add _ l
  split
  · let t : ℚ := cube n
    let L := univ.filter (fun x => 1/(4*t) ≤ w x)
    let _ := resDec G L
    let a := board (residual G L) (cutStep n)
    have d := board_spec (residual G L) (cutStep n)
    have nn : ∀ i, 0 ≤ boosted w L i := by
      intro i
      unfold boosted
      split
      · exact le_rfl
      exact mul_nonneg (by norm_num) (hw i)
    have r := scale_ok (bit a.1) C hc nn cap
    rw [same (fun H [DecidableRel H] => weight H c (boosted w L) C) d.1] at r
    unfold heavy
    apply Refines.pull r
    exact Nat.add_le_add (d.2.1.trans (by
      change squareFee n (cutStep n) ≤ _
      unfold squareFee cutStep lookup cellFee; gcongr)) (by unfold selectFee sweep; gcongr)
  · have r := scale_ok G C hc hw cap
    exact ⟨r.1,r.2.trans (Nat.le_add_left ..)⟩
end Directed.Outer
