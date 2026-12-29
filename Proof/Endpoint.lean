import Primitives
import MeasuredClip
import ScratchSpace
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

def Timed {n m : ℕ} (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0) (A : Ids m)
    (d : Rows n m) (r : ℚ) (b f q : ℕ) (t : ℝ≥0) (L : ℝ) (P : Polynomial ℕ) :=
  let z := measuredJob d A q b r
  IsEFTSpanner G w A z.1 f t ∧
  (totalWeight w z.1 : ℝ) ≤ (12+24*L)*(minimumPreserverWeight G w A q:ℝ) ∧
  z.2 ≤ P.eval (Meter.input n m b q)

set_option maxHeartbeats 900000 in
theorem measured_theorem13 :
    ∃ P : Polynomial ℕ, ∀ {n m f k : ℕ} {E : ℝ},
    0 < n → 0 < f → 0 < k → 0 < E → ∀ (G : Graph (Fin n) (Fin m))
    (A : Ids m) (w : Fin m → ℝ≥0), (∀ x, x ∈ G.vertexSet) →
    (∀ e ∈ A, ∃ x y, G.IsLink e x y ∧ x ≠ y) → (∀ e ∈ A, 0 < w e) →
    let L := extremalLightness n ((1+E)*(2*(k:ℝ)))
    let U := 9+2048/E*(n:ℝ)^((k:ℝ)⁻¹)
    L ≤ U ∧
    ∃ (d : Rows n m) (v : Fin m → ℝ≥0) (b : ℕ) (r : ℚ) (t : ℝ≥0),
      Represents d G v A b ∧ Fits b r ∧ (∀ e ∈ A, 0 < d.cost e) ∧
      (∀ e ∈ A, w e ≤ v e ∧ v e ≤ (1+min (E.toNNReal) 1)*w e) ∧
      2*(k:ℝ)*(1+E)-1 ≤ r ∧ (t:ℝ) = (r:ℝ)*(1+min E 1) ∧
      (t:ℝ) ≤ (1+9*E)*(2*(k:ℝ)-1) ∧
      Timed G w A d r b f (2*f) t L P ∧
      ∀ D : ℝ, 0 < D → Timed G w A d r b f ⌊(2+D)*(f:ℝ)⌋₊ t L P := by
  obtain ⟨P,hP⟩ := multigraph_theorem13
  refine ⟨P,?_⟩
  intro n m f k E hn hf hk hE G A w hall hg hw L U
  obtain ⟨hL,d,v,b,r,t,hd,hr,hpos,hscale,hlo,he,hhi,h₁,h₂⟩ := hP hn hf hk hE G A w hall hg hw
  have bridge : ∀ q, Result G w A d r b f q t L P → Timed G w A d r b f q t L P := by
    intro q hs
    obtain ⟨heq,hwork⟩ := measuredJob_spec hd hall hpos q r
    unfold Timed
    dsimp only
    rw [heq]
    exact ⟨hs.1,hs.2.1,hwork.trans hs.2.2⟩
  exact ⟨hL,d,v,b,r,t,hd,hr,hpos,hscale,hlo,he,hhi,bridge _ h₁,
    fun D hD => bridge _ (h₂ D hD)⟩

end LightEFTSpanners.NativeWeighted.Layers.Tariff
