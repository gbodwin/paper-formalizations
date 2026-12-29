import LinkRuntime
import LinkPromise
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
open Algorithmic Algorithmic.Arithmetic Calibrated
theorem validAnswer {f : Ratio.Solver (Fin n)} {A : Mat (Fin n)} {ε l : ℝ}
    (h : Ratio.schemes A ε l f) (g : Fin n → Fin n → Bool) (i j : Bool) :
    let S := f (if i then bis (Fin n) else free) j
    answer i g S = (Key.Finish.graph g,true,Gate.mask (Key.vs n) S) := by
  intro S
  have e : halves i n S.card=true := by
    cases i with
    | false => rfl
    | true =>
      change decide (S.card=n/2)=true
      apply decide_eq_true
      refine Eq.trans (b:=Fintype.card (Fin n) / 2) ?_ (by rw [Fintype.card_fin])
      cases j
      · exact h.2.2.1.1
      · exact h.2.1.1
  rw [answer,e]
theorem schemes :
    ∃ d : ℕ, ∀ {α : Type} {n k κ U a s : ℕ} [NeZero n] {q : OracleQ n} {o : Weak.Port α}
      {ε : ℚ} {C : ℝ} (g : Fin n → Fin n → Bool),
      port o q (toleranceBits n k κ) κ U → Bits k (ε:ℝ) →
      (∀ M : Mat (Fin n), Quad.VectorEstimate M) → 0 < κ → CutGuarantee q κ →
      (∀ i, g i i=false) → 0 < m (pack (graphQ g)) →
      0 < (ε:ℝ) → (ε:ℝ) ≤ 1 → 0 < a → 2*C*(4*κ+1) ≤ a →
      9*(a:ℝ)^2 / (ε:ℝ)^2 ≤ s → paper (pack (graphQ g)) s C →
      ∃ f : Ratio.Solver (Fin n), Ratio.schemes (pack (graphQ g)) ε (ε*m (pack (graphQ g))/2) f ∧
        ∀ i j : Bool, (program o i j).Runs
          (bound n k κ (Fast.exponent (Fast.factor κ a) ⌈2/(ε:ℝ)⌉₊) d U) (raw k κ ε (graphQ g))
          (Key.Finish.graph g,true,Gate.mask (Key.vs n) (f (if i then bis (Fin n) else free) j)) := by
  obtain ⟨d,t⟩ := runtime
  refine ⟨d,?_⟩
  intro α n k κ U a s _ q o ε C g ho hb vec hk hq hz hm he hu pa hc hs pr
  have nn (p) : 0 ≤ pack (graphQ g) p := by unfold pack graphQ;split <;> norm_num
  have diag (i) : pack (graphQ g) (i,i) = 0 := by simp [pack,graphQ,hz]
  have h := uniform_schemes (graphQ g) ε U vec hk hq nn diag hm he hu pa hc hs pr
  have l := promise g U vec hk hq hm he hu pa hc hs pr
  refine ⟨_,h.1,?_⟩
  intro i j
  have v := t g ho hb l i j
  rw [(h.2 i j).1,validAnswer h.1] at v
  exact v
end GraphRegularity.Gate.Trial.Handoff
