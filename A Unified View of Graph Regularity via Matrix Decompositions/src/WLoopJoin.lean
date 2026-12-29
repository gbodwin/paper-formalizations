import WJoin
import WTLoops
namespace GraphRegularity.Machine
open Cost Algorithmic Calibrated
variable {n k κ s a : ℕ} {C : ℝ} {A : MatrixQ n} {ε : ℚ} {q : OracleQ n}

def halfWord (he : Bits k (ε:ℝ)) : WL.Bill (ε/2) (WL.price (k+2) 1) :=
  WL.runE (.binary .div (.lit ε) (.lit 2)) ⟨⟨he.mono (Nat.le_add_right _ _),
    by change Bits (k+2) ((2:ℚ):ℝ); simpa using WL.natBit (Nat.le_add_left 2 k)⟩,le_rfl⟩

theorem halfSize (he : Bits k (ε:ℝ)) : Bits (k+2) ((halfWord he).out:ℝ) := by
  rw [(halfWord he).exactOut,Rat.cast_div]
  exact he.div (by simpa using WL.natBit (le_refl 2))

def limitLoop (n k κ a p d U : ℕ) :=
  WL.price (k+2) 1 + WL.searchTicks n (k+2) κ U +
    WT.loopBound n (tableBits n k) (Fast.factor κ a) p d

variable [NeZero n]
def loopWordQuery (q : OracleQ n) (κ U : ℕ) (ha : WL.Sized k A) (he : Bits k (ε:ℝ))
    (i j : Bool) :=
  let t := WL.wordStart q κ U (ha.mono (Nat.le_add_right _ 2)) (halfSize he)
  let v := WT.loopWords (indexFin n) 0 (List.finRange n) A (enabled n i) j (tableBits n k)
    (t.out.map data)
  (v.1,(halfWord he).ticks+t.ticks+v.2)

theorem loop_word_schemes (U : ℕ) (ha : WL.Sized k A) (he : Bits k (ε:ℝ))
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : CutGuarantee q κ)
    (bin : Loops.Binary (pack A)) (pe : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1)
    (hc : 0 ≤ C) (pa : 0 < a) (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / (ε:ℝ)^2 ≤ s)
    (pr : ∃ d, Pseudo (pack A) d s (C * Calibrated.weight (pack A))) :
    let Z := (start A (ε/2) q (order n) κ U).1.map data
    let solve := TableRun.loopSolver 0 (List.finRange n) A Z
    Ratio.schemes (pack A) ε (ε*m (Loops.off (pack A))/2) solve ∧
    ∀ i j, (loopWordQuery q κ U ha he i j).1 =
        WT.encode (indexFin n) (solve (if i then bis (Fin n) else free) j) ∧
      (loopWordQuery q κ U ha he i j).2 ≤ limitLoop n k κ a ⌈4/(ε:ℝ)⌉₊ (2^⌈128*(2*C)^2⌉₊) U := by
  intro Z solve
  obtain ⟨Q,hq,good⟩ := promote hk hQ
  have hl := explicitComplete n
  have fit := fast_fit_basis A (threshold A (ε/2) κ) κ U hq hl
  rw [threshold_eq,Rat.cast_div,Rat.cast_ofNat] at fit
  have cap := Rule.size_bound (basisRule hl) vec hk good bin pe hu hc pa factorA hs pr
  have g := uniform_loops A ε U vec hk hQ bin pe hu hc pa factorA hs pr
  refine ⟨g.1,fun i j => ?_⟩
  let t := WL.wordStart q κ U (ha.mono (Nat.le_add_right _ 2)) (halfSize he)
  have d : Loops.useDP (pack A) → WT.Ready (Fintype.card (Fin n)) (tableBits n k)
      (Fast.factor κ a) ⌈4/(ε:ℝ)⌉₊ (t.out.map data) := by
    intro h
    rw [ite_eq_left h] at cap
    rw [t.exactOut,(halfWord he).exactOut]
    exact Rule.ready (basisRule hl) Q κ fit cap (b := tableBits n k)
      (by rw [Fintype.card_fin]; exact Nat.le_add_right _ _)
  have r := WT.loop_executed (indexFin n) 0 (List.finRange n) (List.nodup_finRange n)
    (List.toFinset_finRange n) A (ha.mono (Nat.le_add_left _ _)) (enabled n i) j
    (A := pack A) (fun _ => rfl) bin d (d := 2^⌈128*(2*C)^2⌉₊) (by
      intro h; rw [ite_eq_right h] at cap; exact cap)
  constructor
  · refine r.1.trans ?_
    rw [t.exactOut,(halfWord he).exactOut]
    exact congrArg (WT.encode (indexFin n)) (TableRun.loopQuery_eq _ _ _ _ i j)
  · exact Nat.add_le_add (Nat.add_le_add (halfWord he).within t.within)
      (r.2.trans_eq (by rw [Fintype.card_fin]; rfl))

end GraphRegularity.Machine
