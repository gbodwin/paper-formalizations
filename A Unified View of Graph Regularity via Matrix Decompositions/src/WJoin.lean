import WSeek
import RuleBits
namespace GraphRegularity.Machine
open Cost Algorithmic Calibrated
variable {n k κ s a : ℕ} {C : ℝ} {A : MatrixQ n} {ε : ℚ} {q : OracleQ n}
def indexFin (n : ℕ) := finCongr (Fintype.card_fin n)
def tableBits (n k : ℕ) := Rule.finalSize n + k
def enabled (n : ℕ) (bisect : Bool) (size : ℕ) :=
  if bisect then decide (size = Fintype.card (Fin n)/2) else true
def limitQ (n k κ a p U : ℕ) :=
  WL.searchTicks n k κ U + WT.total n (tableBits n k) (Fast.factor κ a) p

variable [NeZero n]
def wordQuery (q : OracleQ n) (κ U : ℕ) (ha : WL.Sized k A) (he : Bits k (ε:ℝ))
    (i j : Bool) :=
  let t := WL.wordStart q κ U ha he
  let v := WT.executeWords (indexFin n) 0 (List.finRange n) A (enabled n i) j (tableBits n k)
    (t.out.map data)
  (v.1,t.ticks+v.2)

theorem word_schemes (U : ℕ) (ha : WL.Sized k A) (he : Bits k (ε:ℝ))
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : CutGuarantee q κ)
    (hn : ∀ p, 0 ≤ pack A p) (hz : ∀ i, pack A (i,i) = 0) (hm : 0 < m (pack A))
    (pe : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / (ε:ℝ)^2 ≤ s) (pr : paper (pack A) s C) :
    let Z := (start A ε q (order n) κ U).1.map data
    let solve := TableRun.asSolver 0 (List.finRange n) A Z
    Ratio.schemes (pack A) ε (ε*m (pack A)/2) solve ∧
    ∀ i j, (wordQuery q κ U ha he i j).1 =
        WT.encode (indexFin n) (solve (if i then bis (Fin n) else free) j) ∧
      (wordQuery q κ U ha he i j).2 ≤ limitQ n k κ a ⌈2/(ε:ℝ)⌉₊ U := by
  intro Z solve
  obtain ⟨Q,hq,good⟩ := promote hk hQ
  have hl := explicitComplete n
  have fit := fast_fit_basis A (threshold A ε κ) κ U hq hl
  rw [threshold_eq] at fit
  have cap := Rule.cap (basisRule hl) vec hk good hm pe pa hc (Nat.le_ceil _)
    (Fast.enough pe hu hs) ((prefix_iff _ _ _).mp pr)
  have ready := Rule.ready (basisRule hl) Q κ fit cap
    (b := tableBits n k) (by rw [Fintype.card_fin]; exact Nat.le_add_right _ _)
  have g := uniform_schemes A ε U vec hk hQ hn hz hm pe hu pa hc hs pr
  refine ⟨g.1,fun i j => ?_⟩
  let t := WL.wordStart q κ U ha he
  have d : WT.Ready (Fintype.card (Fin n)) (tableBits n k) (Fast.factor κ a)
      ⌈2/(ε:ℝ)⌉₊ (t.out.map data) := by rw [t.exactOut]; exact ready
  have r := WT.executed (indexFin n) 0 (List.finRange n) (List.nodup_finRange n)
    (List.toFinset_finRange n) A (ha.mono (Nat.le_add_left _ _)) (enabled n i) j d
  constructor
  · refine r.1.trans ?_
    rw [t.exactOut]
    exact congrArg (WT.encode (indexFin n)) (TableRun.query_eq _ _ _ _ i j)
  · exact Nat.add_le_add t.within (r.2.trans_eq (by rw [Fintype.card_fin]; rfl))

end GraphRegularity.Machine
