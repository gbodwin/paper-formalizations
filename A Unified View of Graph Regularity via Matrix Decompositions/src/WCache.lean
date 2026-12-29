import WLoopJoin
import WTBuffer
namespace GraphRegularity.Machine
open Cost Algorithmic Calibrated
variable {n k κ s a : ℕ} {C : ℝ} {A : MatrixQ n} {ε : ℚ} {q : OracleQ n}
def cacheCost (n : ℕ) := WT.transfer n (8*n+8)
variable [NeZero n]
def bufferedQuery (q : OracleQ n) (κ U : ℕ) (ha : WL.Sized k A) (he : Bits k (ε:ℝ))
    (i j : Bool) :=
  let t := WL.wordStart q κ U ha he
  let v := WT.executeWords (indexFin n) 0 (List.finRange n) A (enabled n i) j (tableBits n k)
    ((t.out.map data).map (WT.freeze (indexFin n)))
  (v.1,t.ticks+v.2+cacheCost n)

theorem buffered_word_schemes (U : ℕ) (ha : WL.Sized k A) (he : Bits k (ε:ℝ))
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : CutGuarantee q κ)
    (hn : ∀ p, 0 ≤ pack A p) (hz : ∀ i, pack A (i,i) = 0) (hm : 0 < m (pack A))
    (pe : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / (ε:ℝ)^2 ≤ s) (pr : paper (pack A) s C) :
    let Z := (start A ε q (order n) κ U).1.map data
    let solve := TableRun.asSolver 0 (List.finRange n) A Z
    Ratio.schemes (pack A) ε (ε*m (pack A)/2) solve ∧
    ∀ i j, (bufferedQuery q κ U ha he i j).1 =
        WT.encode (indexFin n) (solve (if i then bis (Fin n) else free) j) ∧
      (bufferedQuery q κ U ha he i j).2 ≤ limitQ n k κ a ⌈2/(ε:ℝ)⌉₊ U + cacheCost n := by
  intro Z solve
  have g := word_schemes U ha he vec hk hQ hn hz hm pe hu pa hc hs pr
  refine ⟨g.1,fun i j => ?_⟩
  have eq : bufferedQuery q κ U ha he i j =
      ((wordQuery q κ U ha he i j).1,(wordQuery q κ U ha he i j).2 + cacheCost n) := by
    simp only [bufferedQuery,wordQuery,WT.cache_eq]
  rw [eq]
  exact ⟨(g.2 i j).1,Nat.add_le_add_right (g.2 i j).2 _⟩

def bufferedLoopQuery (q : OracleQ n) (κ U : ℕ) (ha : WL.Sized k A) (he : Bits k (ε:ℝ))
    (i j : Bool) :=
  let t := WL.wordStart q κ U (ha.mono (Nat.le_add_right _ 2)) (halfSize he)
  let v := WT.loopWords (indexFin n) 0 (List.finRange n) A (enabled n i) j (tableBits n k)
    ((t.out.map data).map (WT.freeze (indexFin n)))
  (v.1,(halfWord he).ticks+t.ticks+v.2+cacheCost n)

theorem buffered_loop_word_schemes (U : ℕ) (ha : WL.Sized k A) (he : Bits k (ε:ℝ))
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : CutGuarantee q κ)
    (bin : Loops.Binary (pack A)) (pe : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1)
    (hc : 0 ≤ C) (pa : 0 < a) (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / (ε:ℝ)^2 ≤ s)
    (pr : ∃ d, Pseudo (pack A) d s (C * Calibrated.weight (pack A))) :
    let Z := (start A (ε/2) q (order n) κ U).1.map data
    let solve := TableRun.loopSolver 0 (List.finRange n) A Z
    Ratio.schemes (pack A) ε (ε*m (Loops.off (pack A))/2) solve ∧
    ∀ i j, (bufferedLoopQuery q κ U ha he i j).1 =
        WT.encode (indexFin n) (solve (if i then bis (Fin n) else free) j) ∧
      (bufferedLoopQuery q κ U ha he i j).2 ≤ limitLoop n k κ a ⌈4/(ε:ℝ)⌉₊ (2^⌈128*(2*C)^2⌉₊) U + cacheCost n := by
  intro Z solve
  have g := loop_word_schemes U ha he vec hk hQ bin pe hu hc pa factorA hs pr
  refine ⟨g.1,fun i j => ?_⟩
  have eq : bufferedLoopQuery q κ U ha he i j =
      ((loopWordQuery q κ U ha he i j).1,(loopWordQuery q κ U ha he i j).2 + cacheCost n) := by
    simp only [bufferedLoopQuery,loopWordQuery,WT.cache_eq]
  rw [eq]
  exact ⟨(g.2 i j).1,Nat.add_le_add_right (g.2 i j).2 _⟩

end GraphRegularity.Machine

