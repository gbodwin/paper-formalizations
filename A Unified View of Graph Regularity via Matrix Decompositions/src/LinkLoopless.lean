import LinkEmpties
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
open Algorithmic Algorithmic.Arithmetic Calibrated
open Transport GraphRegularity.Gate.Trial.Handoff.Empty
def solve {α : Type} (o : Weak.Port α) (i j : Bool) := Empty.guard (program (buffered o) i j)

theorem loopless (u : ℕ) :
    ∃ d f₀ : ℕ, ∀ {α : Type} {n k κ U a s : ℕ} {q : OracleQ n} {o : Weak.Port α}
      {ε : ℚ} {C : ℝ} (g : Fin n → Fin n → Bool),
      Bits k (ε:ℝ) → (∀ i, g i i=false) → 0 < (ε:ℝ) → (ε:ℝ) ≤ 1 →
      (has g → port o q (toleranceBits n k κ) κ U ∧ U ≤ fee u n (scale n k κ) ∧
        (∀ M : Mat (Fin n), Quad.VectorEstimate M) ∧ 0 < κ ∧ CutGuarantee q κ ∧
        0 < a ∧ 2*C*(4*κ+1) ≤ a ∧ 9*(a:ℝ)^2 / (ε:ℝ)^2 ≤ s ∧ paper (pack (graphQ g)) s C) →
      ∃ f : Ratio.Solver (Fin n), Ratio.schemes (pack (graphQ g)) ε (ε*m (pack (graphQ g))/2) f ∧
        ∀ i j : Bool, (solve o i j).Runs
          ((n+k+κ+2)^f₀ + 2^((Fast.exponent (Fast.factor κ a) ⌈2/(ε:ℝ)⌉₊ + 1)*d)) (raw k κ ε (graphQ g))
          (Key.Finish.graph g,true,Gate.mask (Key.vs n) (f (if i then bis (Fin n) else free) j)) := by
  obtain ⟨d,f,h⟩ := Transport.complete u
  have b : Growth.Poly (fun p => Growth.size p ^ f) := ⟨f,fun _ => le_rfl⟩
  obtain ⟨f₀,v⟩ := Growth.add Empty.overheadG b
  refine ⟨d,f₀,?_⟩
  intro α n k κ U a s q o ε C g hb hz he hu ok
  have upper : overhead n k κ+(n+k+κ+2)^f ≤ (n+k+κ+2)^f₀ := v (n,k,κ)
  cases test : has g with
  | false =>
    refine ⟨equalSides n,Empty.zero test ε,fun i j => ?_⟩
    exact (Empty.empty (program (buffered o) i j) test hb κ).mono
      (((Nat.le_add_right _ _).trans upper).trans (Nat.le_add_right _ _))
  | true =>
    obtain ⟨ho,hf,vec,hk,hq,pa,hc,hs,pr⟩ := ok test
    obtain ⟨i,_,_⟩ := (hasEq g).mp test
    have : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
    obtain ⟨z,hz',t⟩ := h g ho hf hb vec hk hq hz (Empty.positive test) he hu pa hc hs pr
    refine ⟨z,hz',fun i j => (Empty.nonempty test (t i j)).mono ?_⟩
    rw [←add_assoc]
    exact Nat.add_le_add_right upper _
end GraphRegularity.Gate.Trial.Handoff
