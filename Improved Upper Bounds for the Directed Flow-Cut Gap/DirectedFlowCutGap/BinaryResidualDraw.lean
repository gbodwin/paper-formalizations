import DirectedFlowCutGap.BinaryFamilyDraw

/-! Count and seek on the residual list. Merge only the chosen residual
cut with the paid mask and retain the exact unread tape. -/
namespace DirectedFlowCutGap.BinaryResidualDraw
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open SelectedResidualDraw (Cut emit)
open ForwardFactorScan (solve)
open BinaryFamilyDraw (draw_value draw_relative)

variable {n : ℕ}

def drawCuts (paid : Adjacency n) (cuts : List (Cut n)) (tape : Bits) : Option Bits × ℕ :=
  match cuts with
  | [] => (none,1)
  | x::xs =>
    let selected := BinaryFamilyDraw.draw (x::xs) (Nat.zero_lt_succ _) tape
    match selected.1 with
    | none => (none,selected.2+1)
    | some answer =>
      let encoded := emit paid answer
      (some encoded.1,selected.2+encoded.2+1)

theorem cuts_refine (paid : Adjacency n) (cuts : List (Cut n)) (tape : Bits) :
    (drawCuts paid cuts tape).1 = (SelectedResidualDraw.drawCuts paid cuts tape).1 ∧
    (drawCuts paid cuts tape).2 ≤ 5*(SelectedResidualDraw.drawCuts paid cuts tape).2 := by
  cases cuts with
  | nil => exact ⟨rfl,by change 1 ≤ 5*1; decide⟩
  | cons x xs =>
    have pos : 0 < (x::xs).length := Nat.zero_lt_succ _
    have h := draw_relative _ pos tape
    simp only [drawCuts,SelectedResidualDraw.drawCuts,dite_eq_left pos,draw_value]
    cases (MeasuredDefaultFamilySampler.draw (x::xs) pos tape).1 <;>
      exact ⟨rfl,by dsimp only; omega⟩

def draw (source tape : Bits) : Option Bits × ℕ :=
  let built := solve source
  match built.1 with
  | none => (none,built.2+1)
  | some ⟨_,_,paid,L⟩ =>
    let out := drawCuts paid L tape
    (out.1,built.2+out.2+1)

theorem refine_draw (source tape : Bits) :
    (draw source tape).1 = (ForwardFactorDraw.draw source tape).1 ∧
    (draw source tape).2 ≤ 5*(ForwardFactorDraw.draw source tape).2 := by
  simp only [draw,ForwardFactorDraw.draw]
  cases (solve source).1 with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some result =>
    obtain ⟨n,a,paid,L⟩ := result
    obtain ⟨eq,cost⟩ := cuts_refine paid L tape
    exact ⟨eq,by dsimp only; omega⟩

theorem draw_eq (source tape : Bits) :
    (draw source tape).1 = (ForwardFactorDraw.draw source tape).1 := (refine_draw source tape).1

end DirectedFlowCutGap.BinaryResidualDraw
