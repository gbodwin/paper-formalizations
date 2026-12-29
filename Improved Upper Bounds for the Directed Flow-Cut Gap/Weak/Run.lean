import Weak.Sample
namespace Directed.LDD
open Finset Maker Fair Adaptive
variable {V E : Type} [Fintype V] [LinearOrder V] [Fintype E] [LinearOrder E]
    {r s : ℚ}

def Implemented (A : Finset E → Prop) (b : E → ℚ) (c : Code (Finset E)) :=
    (∀ t X, Code.read t c = .emit X → A X) ∧ Work c (Fintype.card E+2) ∧
    ∃ q, Weak A (fun e => (b e:ℝ)) q ∧ Exact q c

section
variable (G : V → V → Prop) [DecidableRel G] {w : V → ℚ}
    (hw : ∀ e, 0 ≤ w e) (hr : 1 ≤ r) (hn : (Fintype.card V:ℚ) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ e, w e ≤ s^2)

local instance cutDec (X) : Decidable (Cuts G w X) := by unfold Cuts; infer_instance
include hw hr hn hs hW in
def vertexCode :=
  drawCut (vertexBound G hw hr hn hs hW) (fun e => mul_nonneg (hw e) (factor_nn _ hr hs))

include hw hr hn hs hW in
theorem vertexCode_spec :
    Implemented (Cuts G w) (fun e => w e * factor (Fintype.card V) r s)
      (vertexCode G hw hr hn hs hW) :=
  draw_spec (vertexBound G hw hr hn hs hW) _
end

section
variable (g : Edge.Graph V E) {w : E → ℚ}
    (hw : ∀ e, 0 ≤ w e) (hr : 1 ≤ r) (hn : (Fintype.card V:ℚ) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ e, w e ≤ s^2)

local instance edgeDec (X) : Decidable (Edge.Cuts g w X) := by unfold Edge.Cuts; infer_instance
include hw hr hn hs hW in
def edgeCode :=
  drawCut (edgeBound g hw hr hn hs hW) (fun e => mul_nonneg (hw e) (factor_nn _ hr hs))

include hw hr hn hs hW in
theorem edgeCode_spec :
    Implemented (Edge.Cuts g w) (fun e => w e * factor (Fintype.card V) r s)
      (edgeCode g hw hr hn hs hW) :=
  draw_spec (edgeBound g hw hr hn hs hW) _
end
end Directed.LDD
