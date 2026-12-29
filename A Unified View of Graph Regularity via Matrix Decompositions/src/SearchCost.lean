import Cached
import DPTimeRational
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Cost
open Algorithmic Algorithmic.Quad
variable {V : Type} [Fintype V]

/-- Scalar arithmetic, Boolean or indexed memory primitives. One call to the
external ordinary cut algorithm has a separate price U. The form budget
covers one B, one q, a projection or a zero-pivot correction and a comparison. -/
def formWork (n : ℕ) := 64*(n*n+n+1)
def stepWork (n : ℕ) := (2*n+1)*formWork n
def passWork (n : ℕ) := 2*n*stepWork n + 64*(n+1)

def pivotWork {I : Type} (n : ℕ) (a : Pivot.Form (I → ℝ)) :
    ℕ → List (I → ℝ) → ℕ
  | 0,_ => 0
  | _+1,[] => 0
  | t+1,x::l =>
      let cost := (l.length+1)*formWork n
      if a.q x < 0 then cost
      else if a.q x = 0 then
        if (l.find? (fun y => decide (a.B x y ≠ 0))).isSome then cost
        else cost + pivotWork n a t l
      else cost + pivotWork n a t (l.map (a.project x))

theorem pivot_le {I : Type} (n : ℕ) (a : Pivot.Form (I → ℝ))
    (t : ℕ) (l : List (I → ℝ)) (h : l.length ≤ 2*n) :
    pivotWork n a t l ≤ t*stepWork n := by
  induction t generalizing l with
  | zero => simp [pivotWork]
  | succ t ih =>
    rw [Nat.succ_mul,add_comm (t*_)]
    cases l with
    | nil => simp [pivotWork]
    | cons x l =>
      rw [List.length_cons] at h
      have g : (l.length+1)*formWork n ≤ stepWork n := Nat.mul_le_mul_right _ (by omega)
      have f := ih l (by omega)
      have k := ih (l.map (a.project x)) (by rw [List.length_map]; omega)
      rw [pivotWork]
      split_ifs <;> omega

theorem check_le (M : Mat V) (u : V → ℝ) :
    let n := Fintype.card V
    pivotWork n (form M u) (Fintype.card (Bool × V)) (Pivot.Form.axes (Bool × V)) +
      64*(n+1) ≤ passWork n := by
  intro n
  unfold passWork
  rw [show Fintype.card (Bool × V) = 2*n by simp [n]]
  exact Nat.add_le_add_right (pivot_le _ _ _ _ (by simp [Pivot.Form.axes,n])) _

def innerBudget (n j : ℕ) := n*(4*n*j+1)^2+1
def updateWork (n : ℕ) := 32*(n*n+n+1)
def perTrial (n κ T U : ℕ) :=
  (n^2+2)*(U + T*updateWork n) + innerBudget n (8*κ)*(T*passWork n)
def searchBudget (n κ T U : ℕ) :=
  T*updateWork n + n^2*(trials n*perTrial n κ T U)

variable (A : Mat V) (τ : ℝ) (Q : Mat V → Cut V) (κ : ℕ)

/-- Charge each attempted trial its exact oracle list. If the residual fails,
charge the actual number of inner scan visits, reusing the final oracle answer. -/
def trialWork (r t T U : ℕ) :=
  let n := Fintype.card V
  let z := state A τ Q (certificate Q κ) r t
  let M := had A (trial A τ Q z r).F
  let extra := if passed A τ Q r z then 0 else (innerScan M |rect M (Q M)| (8*κ)).2
  (Arithmetic.calls A τ Q z r).length * (U + T*updateWork n) + extra * (T*passWork n)

def schedule (k T U : ℕ) :=
  T*updateWork (Fintype.card V) +
    ∑ r ∈ Icc 1 k, ∑ t ∈ range (outerScan A τ Q κ r).2, trialWork A τ Q κ r t T U

theorem schedule_le (k T U : ℕ) (hk : k ≤ Fintype.card V ^ 2) :
    schedule A τ Q κ k T U ≤ searchBudget (Fintype.card V) κ T U := by
  let n := Fintype.card V
  apply Nat.add_le_add_left
  apply le_trans (b := ∑ _r ∈ Icc 1 k, trials n*perTrial n κ T U)
  · apply sum_le_sum
    intro r hr
    have g : (outerScan A τ Q κ r).2 ≤ trials n := visits _ _ _ _
    apply le_trans (b := ∑ _t ∈ range (outerScan A τ Q κ r).2, perTrial n κ T U)
    · apply sum_le_sum
      intro t _
      unfold trialWork perTrial
      dsimp only
      apply Nat.add_le_add <;> apply Nat.mul_le_mul_right
      · have u : r ≤ n^2 := (mem_Icc.mp hr).2.trans hk
        unfold Arithmetic.calls
        split <;> simp <;> omega
      · split
        · exact Nat.zero_le _
        · exact visits _ _ (Quad.rounds V (8*κ)) _
    · rw [sum_const,card_range,smul_eq_mul]; exact Nat.mul_le_mul_right _ g
  · rw [sum_const,Nat.card_Icc,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem direct_schedule (T U : ℕ) :
    let n := Fintype.card V
    (scan A τ Q κ n).1 = Fast.initial A τ Q κ ∧
    (scan A τ Q κ (n^2)).1.getD (exactList A) = decompose Q κ A τ ∧
    ∀ k ≤ n^2, schedule A τ Q κ k T U ≤ searchBudget n κ T U :=
  ⟨fastEq _ _ _ _,fullEq _ _ _ _,fun k => schedule_le _ _ _ _ k T U⟩

end GraphRegularity.Cost
