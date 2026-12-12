import DirectedFlowCutGap.StoredCountDraw

/-! The graph solver uses the counts returned from the addressed heap.
The only outer family test before counting is a list constructor test. -/
namespace DirectedFlowCutGap.StoredCountWire
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open SelectedResidualDraw (Cut)
open StoredResidualFrames (build build_spec)
open StoredResidualWire (render)
open StoredFamilyPolynomial (size)
open ForwardFactorScan (solve)
open Polynomial

variable {n : ℕ}

def sample (tape : Bits) : List Bits → Option Bits × ℕ
  | [] => (none,0)
  | x::xs => render (StoredCountDraw.draw (x::xs) (Nat.zero_lt_succ _) tape)

def drawCuts (paid : Adjacency n) (xs : List (Cut n)) (tape : Bits) : Option Bits × ℕ :=
  let data := build paid xs
  let out := sample tape data.1
  (out.1,data.2+out.2+8)

def CountCost (p : Polynomial ℕ) : Prop :=
  ∀ (xs : List Bits) (source : Bits), (StoredCountExecution.measure xs source).2 ≤ p.eval (size xs)

attribute [local irreducible] StoredFamilyDraw.draw StoredCountDraw.draw StoredResidualFrames.finish in
theorem sample_spec {p : Polynomial ℕ} (cover : CountCost p)
    (xs : List Bits) (pos : 0 < xs.length) (tape : Bits) :
    let old := render (StoredFamilyDraw.draw xs pos tape)
    (sample tape xs).1 = old.1 ∧ (sample tape xs).2 ≤ old.2+p.eval (size xs)+8 := by
  cases xs with
  | nil => cases pos
  | cons x xs =>
    obtain ⟨eq,paid⟩ := StoredCountDraw.compare_draw _ pos tape
    have fee := cover (x::xs) tape
    simp only [sample,render,eq]
    cases (StoredFamilyDraw.draw (x::xs) pos tape).1 <;> exact ⟨rfl,by dsimp only; omega⟩

attribute [local irreducible] build render in
theorem cuts_spec {p : Polynomial ℕ} (cover : CountCost p)
    (paid : Adjacency n) (xs : List (Cut n)) (tape : Bits) :
    let old := StoredResidualWire.drawCuts paid xs tape
    (drawCuts paid xs tape).1 = old.1 ∧
      (drawCuts paid xs tape).2 ≤ old.2+StoredResidualWire.limit p n xs.length := by
  obtain ⟨eq,_,len⟩ := build_spec paid xs
  have raised := PhysicalIntegerRoundingCost.eval_mono p ((congrArg size eq).le.trans len)
  by_cases pos : 0 < (build paid xs).1.length
  · obtain ⟨same,fee⟩ := sample_spec cover _ pos tape
    simp only [drawCuts,StoredResidualWire.drawCuts,dite_eq_left pos,StoredResidualWire.limit]
    exact ⟨same,by omega⟩
  · have empty : (build paid xs).1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [drawCuts,StoredResidualWire.drawCuts,dite_eq_right pos]
    simp only [empty,sample]
    exact ⟨trivial,by omega⟩

def draw (source tape : Bits) : Option Bits × ℕ :=
  let built := solve source
  match built.1 with
  | none => (none,built.2+1)
  | some ⟨_,_,paid,L⟩ =>
    let out := drawCuts paid L tape
    (out.1,built.2+out.2+1)

theorem draw_spec {p : Polynomial ℕ} (cover : CountCost p) (source tape : Bits) :
    (draw source tape).1 = (StoredResidualWire.draw source tape).1 ∧
    (draw source tape).2 ≤ (StoredResidualWire.draw source tape).2+
      (StoredResidualCost.extra p).eval source.length := by
  simp only [draw,StoredResidualWire.draw]
  cases found : (solve source).1 with
  | none => exact ⟨rfl,Nat.le_add_right _ _⟩
  | some result =>
    obtain ⟨n,a,paid,xs⟩ := result
    obtain ⟨dim,rows⟩ := StoredResidualLength.bounds found
    obtain ⟨same,cost⟩ := cuts_spec cover paid xs tape
    have price := (cost.trans (Nat.add_le_add_left (StoredResidualCost.limit_mono p dim rows) _))
    rw [← StoredResidualCost.extra_eval] at price
    exact ⟨same,by dsimp only; omega⟩

theorem draw_eq (source tape : Bits) :
    (draw source tape).1 = (StoredResidualWire.draw source tape).1 := by
  obtain ⟨_,cover⟩ := StoredCountPolynomial.polynomial
  exact (draw_spec cover source tape).1

end DirectedFlowCutGap.StoredCountWire
