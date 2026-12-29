import Weak.Exact
namespace Directed.LDD
open Finset Adaptive
variable {E : Type} [Fintype E] [DecidableEq E]
    {A : Finset E → Prop} {b : E → ℝ}

def Weak (A : Finset E → Prop) (b : E → ℝ) (p : Law (Finset E)) : Prop :=
  (∀ i, A (p.out i)) ∧ ∀ e, p.prob (fun X => e ∈ X) ≤ b e

theorem iff_loss (hb : ∀ e, 0 ≤ b e) :
    Bound A b ↔ ∃ p, Weak A b p := by
  classical
  constructor
  · intro h
    obtain ⟨p,q⟩ := exactMix h hb
    refine ⟨⟨Subtype A,p,Subtype.val,q.nn,q.total⟩,q.cuts,fun e => ?_⟩
    simpa [Law.prob,Law.mean,mul_ite] using q.cap e
  rintro ⟨p,h,t⟩
  apply Mix.bound (I:=p.I) (X:=p.out) (p:=p.wt)
  refine ⟨h,p.nn,p.total,fun e => ?_⟩
  simpa [Law.prob,Law.mean,mul_ite] using t e

variable {V : Type} [LinearOrder V] [Fintype V] {K : Type}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {r s : K}

def factor (n : ℕ) (r s : K) := slack n * min r s

theorem factor_nn (n : ℕ) (hr : 1 ≤ r) (hs : 0 ≤ s) : 0 ≤ factor n r s :=
  mul_nonneg (zero_le_one.trans (slack_one _)) (le_min (zero_le_one.trans hr) hs)

theorem vertexBound (G : V → V → Prop) [DecidableRel G] {w : V → K}
    (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hn : (Fintype.card V:K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    Bound (Cuts G w) (fun i => w i * factor (Fintype.card V) r s) := by
  intro c hc
  obtain ⟨X,hX⟩ := solve_total G c w
  obtain ⟨a,d⟩ := vertex_main hc hw hr hn hs hW hX
  exact ⟨X,a,by simpa only [bill,factor,sum_mul,mul_assoc] using d⟩

theorem edgeBound (g : Edge.Graph V E) {w : E → K}
    (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ r) (hn : (Fintype.card V:K) ≤ r^3)
    (hs : 0 ≤ s) (hW : ∑ i, w i ≤ s^2) :
    Bound (Edge.Cuts g w) (fun i => w i * factor (Fintype.card V) r s) := by
  intro c hc
  obtain ⟨X,hX⟩ := Edge.solve_total g c w
  obtain ⟨a,d⟩ := edge_main hc hw hr hn hs hW hX
  exact ⟨X,a,by simpa only [bill,factor,sum_mul,mul_assoc] using d⟩

variable {R S δ : ℝ}

omit [Fintype E] [DecidableEq E] in
theorem rescale {w : E → ℝ} {U : Finset E} (hd : 0 < δ) :
    1 ≤ ∑ e ∈ U, w e / δ ↔ δ ≤ ∑ e ∈ U, w e := by
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,one_le_div hd]

theorem vertexLDD (G : V → V → Prop) [DecidableRel G] {w : V → ℝ}
    (hd : 0 < δ) (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ R) (hn : (Fintype.card V:ℝ) ≤ R^3)
    (hs : 0 ≤ S) (hW : (∑ i, w i)/δ ≤ S^2) :
    ∃ p : Law (Finset V),
      (∀ i a b, (∀ T, Can G T a b → δ ≤ ∑ e ∈ T, w e) →
        ∀ T, Can G T a b → ∃ e ∈ T, e ∈ p.out i) ∧
      ∀ e, p.prob (fun X => e ∈ X) ≤ w e/δ * factor (Fintype.card V) R S := by
  have nonneg (i) := div_nonneg (hw i) hd.le
  obtain ⟨p,t,z⟩ := (iff_loss fun i => mul_nonneg (nonneg i) (factor_nn _ hr hs)).mp
    (vertexBound G nonneg hr hn hs (by simpa only [div_eq_mul_inv,← sum_mul] using hW))
  exact ⟨p,fun i a b h => t i a b (fun T f => (rescale hd).mpr (h T f)),z⟩

theorem edgeLDD (g : Edge.Graph V E) {w : E → ℝ}
    (hd : 0 < δ) (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ R) (hn : (Fintype.card V:ℝ) ≤ R^3)
    (hs : 0 ≤ S) (hW : (∑ i, w i)/δ ≤ S^2) :
    ∃ p : Law (Finset E),
      (∀ i a b, (∀ T, Edge.Walk g T a b → δ ≤ ∑ e ∈ T, w e) →
        ∀ T, Edge.Walk g T a b → ∃ e ∈ T, e ∈ p.out i) ∧
      ∀ e, p.prob (fun X => e ∈ X) ≤ w e/δ * factor (Fintype.card V) R S := by
  have nonneg (i) := div_nonneg (hw i) hd.le
  obtain ⟨p,t,z⟩ := (iff_loss fun i => mul_nonneg (nonneg i) (factor_nn _ hr hs)).mp
    (edgeBound g nonneg hr hn hs (by simpa only [div_eq_mul_inv,← sum_mul] using hW))
  exact ⟨p,fun i a b h => t i a b (fun T f => (rescale hd).mpr (h T f)),z⟩
end Directed.LDD
