import RuleSchemes
import BasisSearch
import RefineRunOracle
namespace GraphRegularity.Machine
open Algorithmic Algorithmic.Arithmetic Calibrated
variable {n : ℕ}

def CutGuarantee (q : OracleQ n) (κ : ℕ) :=
  ∀ D C, (RefineRun.readCut D C).1 ≤ (κ:ℚ) * (RefineRun.readCut D (q D)).1

theorem promote {q : OracleQ n} {κ : ℕ} (hk : 0 < κ) (good : CutGuarantee q κ) :
    ∃ Q : OracleR n, Match q Q ∧ Oracle.Guarantee Q κ := by
  obtain ⟨Q,e,g⟩ := RefineRun.rational_oracle q κ good
  obtain ⟨Q',agree,ok⟩ := Arithmetic.extend hk g
  exact ⟨Q',fun M => (e M).trans (agree (pack M) (fun p => RingHom.mem_fieldRange.mpr ⟨M p,rfl⟩)),ok⟩

variable [NeZero n] (A : MatrixQ n) (ε : ℚ) (U : ℕ)
variable {q : OracleQ n} {κ a s : ℕ} {C : ℝ}

omit [NeZero n] in
theorem explicit_cost :
    (start A ε q (order n) κ U).2 ≤ allPasses n κ U :=
  (seek_le A _ q κ U ord_len.le n 1 (Nat.add_le_add_right (Nat.le_self_pow (by decide) n) 1)).trans
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) n))
theorem uniform_schemes
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : CutGuarantee q κ)
    (hn : ∀ p, 0 ≤ pack A p) (hz : ∀ i, pack A (i,i) = 0) (hm : 0 < m (pack A))
    (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / (ε:ℝ)^2 ≤ s) (pr : paper (pack A) s C) :
    let Z := (start A ε q (order n) κ U).1.map data
    let solve := TableRun.asSolver 0 (List.finRange n) A Z
    Ratio.schemes (pack A) ε (ε*m (pack A)/2) solve ∧
    ∀ i j, (select A ε q (order n) κ U i j).1 = solve (if i then bis (Fin n) else free) j ∧
      (select A ε q (order n) κ U i j).2 ≤ n*n+8+allPasses n κ U+
        DPTime.bound n (Fast.factor κ a) ⌈2/(ε:ℝ)⌉₊ 0 0 (TableRun.each n) := by
  intro Z solve
  obtain ⟨Q,hq,good⟩ := promote hk hQ
  have hl := explicitComplete n
  have fit := fast_fit_basis A (threshold A ε κ) κ U hq hl
  rw [threshold_eq] at fit
  have g := Rule.fast (basisRule hl) 0 (List.finRange n) (List.nodup_finRange n)
    (List.toFinset_finRange n) (A := pack A) (B := A) (fun _ => rfl) vec hk good hn hz hm he hu pa hc hs pr fit
  rw [Fintype.card_fin] at g
  exact ⟨g.1,fun i j => ⟨TableRun.query_eq _ _ _ _ _ _,
    Nat.add_le_add (Nat.add_le_add_left (explicit_cost A ε U) _) (g.2 i j)⟩⟩

theorem uniform_loops
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : CutGuarantee q κ)
    (bin : Loops.Binary (pack A)) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1)
    (hc : 0 ≤ C) (pa : 0 < a) (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / (ε:ℝ)^2 ≤ s)
    (pr : ∃ d, Pseudo (pack A) d s (C * Calibrated.weight (pack A))) :
    let Z := (start A (ε/2) q (order n) κ U).1.map data
    let solve := TableRun.loopSolver 0 (List.finRange n) A Z
    Ratio.schemes (pack A) ε (ε*m (Loops.off (pack A))/2) solve ∧
    ∀ i j, (selectLoops A ε q (order n) κ U i j).1 = solve (if i then bis (Fin n) else free) j ∧
      (selectLoops A ε q (order n) κ U i j).2 ≤ n*n+9+allPasses n κ U+
        TableRun.loopLimit n (Fast.factor κ a) ⌈4/(ε:ℝ)⌉₊ (2^⌈128*(2*C)^2⌉₊) := by
  intro Z solve
  obtain ⟨Q,hq,good⟩ := promote hk hQ
  have hl := explicitComplete n
  have fit := fast_fit_basis A (threshold A (ε/2) κ) κ U hq hl
  rw [threshold_eq,Rat.cast_div,Rat.cast_ofNat] at fit
  have g := Rule.loopSchemes (basisRule hl) 0 (List.finRange n) (List.nodup_finRange n)
    (List.toFinset_finRange n) (A := pack A) (B := A) (fun _ => rfl) vec hk good bin he hu hc pa factorA hs pr (fun _ => fit)
  rw [Fintype.card_fin] at g
  exact ⟨g.1,fun i j => ⟨TableRun.loopQuery_eq _ _ _ _ _ _,
    Nat.add_le_add (Nat.add_le_add_left (explicit_cost A (ε/2) U) _) (g.2 i j)⟩⟩

end GraphRegularity.Machine
