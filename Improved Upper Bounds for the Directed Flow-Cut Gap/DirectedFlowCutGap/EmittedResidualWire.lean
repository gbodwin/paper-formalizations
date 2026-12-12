import DirectedFlowCutGap.EmittedFamilyPolynomial

/-! The graph wrapper uses the actual joined bytes from the machine's
request and emit trace. Nothing is looked up or appended afterward. -/
namespace DirectedFlowCutGap.EmittedResidualWire
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open SelectedResidualDraw (Cut)
open StoredResidualFrames (build build_spec)
open StoredFamilyPolynomial (size)
open ForwardFactorScan (solve)
open Polynomial

variable {n : ℕ}

def sample (tape : Bits) : List Bits → Option Bits × ℕ
  | [] => (none,0)
  | x::xs =>
    EmittedFamilyDraw.draw (x::xs) tape

def drawCuts (paid : Adjacency n) (xs : List (Cut n)) (tape : Bits) : Option Bits × ℕ :=
  let data := build paid xs
  let out := sample tape data.1
  (out.1,data.2+out.2+8)

def SamplerCost (p : Polynomial ℕ) : Prop := ∀ (xs : List Bits), 0 < xs.length → ∀ tape,
    (EmittedFamilyDraw.draw xs tape).2 ≤ p.eval (size xs)

attribute [local irreducible] EmittedFamilyDraw.draw FusedFamilyDraw.draw
  BinaryCounterMaterialization.appendCopy in
theorem sample_spec {p : Polynomial ℕ} (cover : SamplerCost p)
    (xs : List Bits) (tape : Bits) :
    let old := FusedResidualWire.sample tape xs
    (sample tape xs).1 = old.1 ∧ (sample tape xs).2 ≤ old.2+p.eval (size xs) := by
  cases xs with
  | nil => exact ⟨rfl,Nat.le_add_right _ _⟩
  | cons x xs =>
    have pos : 0 < (x::xs).length := Nat.zero_lt_succ _
    have fee := cover _ pos tape
    have eq := (EmittedFamilyDraw.draw_spec _ pos tape).1
    simp only [sample,FusedResidualWire.sample,eq]
    cases (FusedFamilyDraw.draw (x::xs) tape).1 with
    | none => exact ⟨rfl,by omega⟩
    | some answer =>
      exact ⟨congrArg some (BinaryCounterMaterialization.appendCopy_spec answer.1 answer.2).1.symm,by omega⟩

theorem cuts_spec {p : Polynomial ℕ} (cover : SamplerCost p)
    (paid : Adjacency n) (xs : List (Cut n)) (tape : Bits) :
    let old := FusedResidualWire.drawCuts paid xs tape
    (drawCuts paid xs tape).1 = old.1 ∧
      (drawCuts paid xs tape).2 ≤ old.2+StoredResidualWire.limit p n xs.length := by
  obtain ⟨eq,_,len⟩ := build_spec paid xs
  have raised := PhysicalIntegerRoundingCost.eval_mono p ((congrArg size eq).le.trans len)
  obtain ⟨same,fee⟩ := sample_spec cover (build paid xs).1 tape
  simp only [drawCuts,FusedResidualWire.drawCuts,StoredResidualWire.limit]
  exact ⟨same,by omega⟩

def draw (source tape : Bits) : Option Bits × ℕ :=
  let built := solve source
  match built.1 with
  | none => (none,built.2+1)
  | some ⟨_,_,paid,L⟩ =>
    let out := drawCuts paid L tape
    (out.1,built.2+out.2+1)

theorem draw_spec {p : Polynomial ℕ} (cover : SamplerCost p) (source tape : Bits) :
    (draw source tape).1 = (FusedResidualWire.draw source tape).1 ∧
    (draw source tape).2 ≤ (FusedResidualWire.draw source tape).2+
      (StoredResidualCost.extra p).eval source.length := by
  simp only [draw,FusedResidualWire.draw]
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
    (draw source tape).1 = (FusedResidualWire.draw source tape).1 := by
  obtain ⟨_,cover⟩ := EmittedFamilyPolynomial.polynomial
  exact (draw_spec cover source tape).1

end DirectedFlowCutGap.EmittedResidualWire
