import PartWall
import PartMode
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
open Algorithmic Algorithmic.Arithmetic Calibrated
variable {q : OracleQ n} {a r : ℕ} {C : ℝ}
noncomputable def exponent (κ a : ℕ) (ε : ℚ) := Fast.exponent (Fast.factor κ a) ⌈4/(ε:ℝ)⌉₊
noncomputable def smallPool (C : ℝ) : ℕ := 2^⌈128*(2*C)^2⌉₊
theorem alternatives [NeZero n] (g : Fin n → Fin n → Bool) (U : ℕ)
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hq : CutGuarantee q κ) (bin : Loops.Binary (pack (graphQ g)))
    (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1)
    (hc : 0 ≤ C) (ha : 0 < a) (fa : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / (ε:ℝ)^2 ≤ r)
    (pr : ∃ d, Pseudo (pack (graphQ g)) d r (C * Calibrated.weight (pack (graphQ g)))) :
    if (TableRun.guardDP (graphQ g)).1 then
      Limited (exponent κ a ε) (chosen g (ε/2) q κ U)
    else (Loops.pool (pack (graphQ g))).card ≤ smallPool C * (n+1) := by
  obtain ⟨Q,h,good⟩ := promote hk hq
  have hl := explicitComplete n
  have p := Rule.size_bound (basisRule hl) vec hk good bin he hu hc ha fa hs pr
  have e := TableRun.guard_ok (B:=graphQ g) (A:=pack (graphQ g)) (fun _ => rfl)
  split
  next yes =>
    rw [ite_eq_left (e.mp yes)] at p
    have fit := fast_fit_basis (graphQ g) (threshold (graphQ g) (ε/2) κ) κ U h hl
    rw [threshold_eq,Rat.cast_div,Rat.cast_ofNat] at fit
    exact limited (Handoff.length g (ε/2) q κ U) fit p
  next no =>
    rw [ite_eq_right (mt e.mpr no),Fintype.card_fin] at p
    exact p
end GraphRegularity.Gate.Trial.Partition.Looped
