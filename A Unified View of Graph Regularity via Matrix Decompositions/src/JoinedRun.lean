import SearchPricing
namespace GraphRegularity.Machine
open Algorithmic Algorithmic.Arithmetic Calibrated

variable {n : ℕ} [NeZero n] (A : MatrixQ n) (ε : ℚ) (q : OracleQ n) (l : Axes n) (κ U : ℕ)

def threshold := ε*((∑ p, A p)/2)/(2*(4*κ+1))
omit [NeZero n] in
theorem threshold_eq : (threshold A ε κ:ℝ) = Fast.tol κ ε (m (pack A)) := by
  simp [threshold,Fast.tol,m,total,pack]

def start := seek A (threshold A ε κ) q l κ U n 1
def select (bisect maximise : Bool) :=
  let t := start A ε q l κ U
  let v := TableRun.query 0 (List.finRange n) A (t.1.map data) bisect maximise
  (v.1,n*n+8+t.2+v.2)

def selectLoops (bisect maximise : Bool) :=
  let t := start A (ε/2) q l κ U
  let v := TableRun.loopQuery 0 (List.finRange n) A (t.1.map data) bisect maximise
  (v.1,n*n+9+t.2+v.2)

variable {q l κ} {Q : OracleR n} {C : ℝ} {a s : ℕ}
omit [NeZero n] in
theorem start_le (hl : Compatible l) :
    (start A ε q l κ U).2 ≤ allPasses n κ U :=
  search_cost A _ q κ U hl n (Nat.le_self_pow (by decide) n)

theorem correct (hq : Match q Q) (hl : Compatible l)
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : RationalGuarantee Q κ)
    (hn : ∀ p, 0 ≤ pack A p) (hz : ∀ i, pack A (i,i) = 0) (hm : 0 < m (pack A))
    (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / (ε:ℝ)^2 ≤ s) (pr : paper (pack A) s C) :
    let Z := (start A ε q l κ U).1.map data
    let solve := TableRun.asSolver 0 (List.finRange n) A Z
    Ratio.schemes (pack A) ε (ε*m (pack A)/2) solve ∧
    ∀ i j, (select A ε q l κ U i j).1 = solve (if i then bis (Fin n) else free) j ∧
      (select A ε q l κ U i j).2 ≤ n*n+8+allPasses n κ U+
        DPTime.bound n (Fast.factor κ a) ⌈2/(ε:ℝ)⌉₊ 0 0 (TableRun.each n) := by
  intro Z solve
  have fit := fast_fit A (threshold A ε κ) κ U hq hl
  rw [threshold_eq] at fit
  have g := TableRun.fast 0 (List.finRange n) (List.nodup_finRange n)
    (List.toFinset_finRange n) (A := pack A) (B := A) (fun _ => rfl) vec hk hQ
    (RingHom.mem_fieldRange.mpr ⟨ε,rfl⟩) hn hz hm he hu pa hc hs pr fit
  rw [Fintype.card_fin] at g
  exact ⟨g.1,fun i j => ⟨TableRun.query_eq _ _ _ _ _ _,
    Nat.add_le_add (Nat.add_le_add_left (start_le A ε U hl) _) (g.2 i j)⟩⟩

theorem correctLoops (hq : Match q Q) (hl : Compatible l)
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : RationalGuarantee Q κ)
    (bin : Loops.Binary (pack A)) (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1)
    (hc : 0 ≤ C) (pa : 0 < a) (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / (ε:ℝ)^2 ≤ s)
    (pr : ∃ d, Pseudo (pack A) d s (C * Calibrated.weight (pack A))) :
    let Z := (start A (ε/2) q l κ U).1.map data
    let solve := TableRun.loopSolver 0 (List.finRange n) A Z
    Ratio.schemes (pack A) ε (ε*m (Loops.off (pack A))/2) solve ∧
    ∀ i j, (selectLoops A ε q l κ U i j).1 = solve (if i then bis (Fin n) else free) j ∧
      (selectLoops A ε q l κ U i j).2 ≤ n*n+9+allPasses n κ U+
        TableRun.loopLimit n (Fast.factor κ a) ⌈4/(ε:ℝ)⌉₊ (2^⌈128*(2*C)^2⌉₊) := by
  intro Z solve
  have fit := fast_fit A (threshold A (ε/2) κ) κ U hq hl
  rw [threshold_eq,Rat.cast_div,Rat.cast_ofNat] at fit
  have g := TableRun.loopSchemes 0 (List.finRange n) (List.nodup_finRange n)
    (List.toFinset_finRange n) (A := pack A) (B := A) (fun _ => rfl) vec hk hQ
    (RingHom.mem_fieldRange.mpr ⟨ε,rfl⟩) bin he hu hc pa factorA hs pr (fun _ => fit)
  rw [Fintype.card_fin] at g
  exact ⟨g.1,fun i j => ⟨TableRun.loopQuery_eq _ _ _ _ _ _,
    Nat.add_le_add (Nat.add_le_add_left (start_le A (ε/2) U hl) _) (g.2 i j)⟩⟩

end GraphRegularity.Machine
