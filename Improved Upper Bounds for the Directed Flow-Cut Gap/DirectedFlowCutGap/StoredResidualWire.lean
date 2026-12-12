import DirectedFlowCutGap.StoredResidualFrames

/-! The addressed lookup returns the exact output prefix. Restore the
untouched suffix using a charged copy of the prefix only. -/
namespace DirectedFlowCutGap.StoredResidualWire
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open SelectedResidualDraw (Cut)
open StoredResidualFrames (build build_spec frame rows finish finish_spec fee width)
open DefaultDrawProjection (Result project draw_map)
open StoredFamilyPolynomial (size)
open PhysicalIntegerRoundingCost (eval_mono)
open Polynomial

variable {n : ℕ}

def render (selected : Option (Result Bits) × ℕ) : Option Bits × ℕ :=
  match selected.1 with
  | none => (none,selected.2+8)
  | some answer =>
    let out := finish answer
    (some out.1,selected.2+out.2+8)

def drawCuts (paid : Adjacency n) (xs : List (Cut n)) (tape : Bits) : Option Bits × ℕ :=
  let data := build paid xs
  if positive : 0 < data.1.length then
    let out := render (StoredFamilyDraw.draw data.1 positive tape)
    (out.1,data.2+out.2+8)
  else (none,data.2+8)

def Covers (p : Polynomial ℕ) : Prop := ∀ (xs : List Bits) (pos : 0 < xs.length) (tape : Bits),
    (StoredFamilyDraw.draw xs pos tape).2 ≤ p.eval (size xs)

def limit (p : Polynomial ℕ) (n count : ℕ) : ℕ :=
  4+count*(fee n+8)+(p.eval (count*(1+width n))+(2*width n+1)+8)+8

attribute [local irreducible] StoredFamilyDraw.draw MeasuredDefaultFamilySampler.draw
  SelectedResidualDraw.emit frame build in
set_option maxHeartbeats 500000 in
theorem cuts_spec {p : Polynomial ℕ} (cover : Covers p)
    (paid : Adjacency n) (xs : List (Cut n)) (tape : Bits) :
    (drawCuts paid xs tape).1 = (SelectedResidualDraw.drawCuts paid xs tape).1 ∧
    (drawCuts paid xs tape).2 ≤ limit p n xs.length := by
  obtain ⟨eq,work,len⟩ := build_spec paid xs
  have number : (build paid xs).1.length = xs.length := by rw [eq,rows,List.length_map]
  by_cases positive : 0 < xs.length
  · have yes : 0 < (build paid xs).1.length := number.symm ▸ positive
    let tag := fun c => (frame paid c).1
    have projected : (StoredFamilyDraw.draw (build paid xs).1 yes tape).1 =
        (MeasuredDefaultFamilySampler.draw xs positive tape).1.map (project tag) := by
      rw [StoredFamilyDraw.draw_eq]
      have shift (ys : List Bits) (h : ys = rows paid xs) (pos : 0 < ys.length) :
          (MeasuredDefaultFamilySampler.draw ys pos tape).1 =
            (MeasuredDefaultFamilySampler.draw xs positive tape).1.map (project tag) := by
        subst ys
        exact congrArg Prod.fst (draw_map tag xs positive tape)
      exact shift _ eq yes
    have cost := (cover _ yes tape).trans (eval_mono p ((congrArg size eq).le.trans len))
    simp only [drawCuts,dite_eq_left yes,render,projected,SelectedResidualDraw.drawCuts,dite_eq_left positive,limit]
    cases (MeasuredDefaultFamilySampler.draw xs positive tape).1 with
    | none => exact ⟨rfl,by dsimp only [Option.map_none]; omega⟩
    | some answer =>
      obtain ⟨same,paidOut⟩ := finish_spec paid answer
      dsimp only [Option.map_some]
      exact ⟨congrArg some same,by unfold tag; omega⟩
  · have no : ¬ 0 < (build paid xs).1.length := by rw [number]; exact positive
    simp only [drawCuts,dite_eq_right no,SelectedResidualDraw.drawCuts,dite_eq_right positive,limit]
    exact ⟨trivial,by omega⟩

def draw (source tape : Bits) : Option Bits × ℕ :=
  let built := ForwardFactorScan.solve source
  match built.1 with
  | none => (none,built.2+1)
  | some ⟨_,_,paid,L⟩ =>
    let out := drawCuts paid L tape
    (out.1,built.2+out.2+1)

theorem draw_eq (source tape : Bits) :
    (draw source tape).1 = (ForwardFactorDraw.draw source tape).1 := by
  obtain ⟨_,cover⟩ := StoredFamilyDraw.draw_polynomial
  simp only [draw,ForwardFactorDraw.draw]
  cases (ForwardFactorScan.solve source).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,a,paid,L⟩ := result
    exact (cuts_spec cover paid L tape).1

end DirectedFlowCutGap.StoredResidualWire
