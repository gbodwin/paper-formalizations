import LocalError.ChooseDegree
namespace LocalError.Finish
open SimpleGraph Finset Network Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {vs : List V} {w : Sym2 V → ℚ}

structure Report (V : Type) where
  output : Result V
  probes : ℕ

def compute (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (P : Finset (V × V)) (six : Bool) (ε : ℚ) : Report V :=
  if P = ∅ then ⟨⟨∅,0,0,0,0⟩,0⟩ else
  let d := root (power six) P.card
  let h := start G vs w d vs
  ⟨assemble G vs w h.1 P six ε (width six (Fintype.card V) d),h.2⟩

theorem compute_spec {N : Network V} [DecidableRel N.G.Adj]
    (hv : ∀ v, v ∈ vs) (hd : vs.Nodup) (hw : ∀ e, (w e : ℝ) = N.w e)
    (P : Finset (V × V)) (six : Bool) (ε : ℚ) (he : 0 < ε) :
    let n := Fintype.card V
    let b := compute N.G vs w P six ε
    let k := power six
    N.Spans P b.output.edges (base six+(ε:ℝ)) ∧
    b.output.edges.card^k ≤ (2*factor ⌈8/(ε:ℝ)⌉₊)^k*n^k*P.card ∧
    Counters n P.card b.output ∧ b.probes ≤ n*(n+2*P.card*n) := by
  by_cases hz : P = ∅
  · subst P
    simp [compute,Valid,Spans,Counters,zero_pow (show power six ≠ 0 by cases six <;> decide)]
  let d := root (power six) P.card
  let R := ⌈8/(ε:ℝ)⌉₊
  have he' : 0 < (ε:ℝ) := by exact_mod_cast he
  have hr : 8 ≤ (R:ℝ)*ε := (div_le_iff₀ he').mp (Nat.le_ceil _)
  obtain ⟨hd0,hdp,hp,hu⟩ := root_spec (show 0 < power six by cases six <;> decide)
    (card_pos.mpr (nonempty_iff_ne_empty.mpr hz))
  obtain ⟨eq,hc⟩ := start_meter N.G hv hd w d
  obtain ⟨hs,hb⟩ := assemble_spec hv hw P six ε he'.le hr d (width six (Fintype.card V) d)
  have hh := combine hd0 hp hb
  dsimp only [compute]
  rw [ite_eq_right hz,eq]
  refine ⟨hs,(Nat.pow_le_pow_left hh _).trans ?_,assemble_counts _ hv hd _ _ _ _ _ _,hc.trans ?_⟩
  · rw [mul_pow]
    exact (Nat.mul_le_mul_left _ hu).trans (le_of_eq (by rw [mul_pow,mul_pow];ring))
  · unfold d
    gcongr
end LocalError.Finish
